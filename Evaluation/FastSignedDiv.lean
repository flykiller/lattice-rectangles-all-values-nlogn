import FastSignedFold
import FastOperandProject
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ} {x y : ℤ}

def adjust : Block := .guard 7 (.op .sub 2 6 2)
def signedDiv : Block := foldStart ▷ quotient ▷ adjust

theorem adjustSpec (hy : 0 < y) (z : Word w) (s : Bank w)
    (h2 : s 2 = ((payload x / y.toNat : ℕ):Word w))
    (h6 : s 6 = -1) (h7 : signFlag s ↔ 0 ≤ x) :
    ∃ t, Bound z adjust s t 2 ∧ t 2 = ((x/y:ℤ):Word w) := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, y = ((d+1:ℕ):ℤ) := ⟨y.toNat-1,by omega⟩
  cases x with
  | ofNat a =>
    exact ⟨s, (Does.skip (h7.mpr (Int.natCast_nonneg _))).bound.up (by decide),h2⟩
  | negSucc a =>
    have hh : (s 7).val ≠ 0 := mt h7.mp (by omega)
    refine ⟨gate s .sub 2 6 2, (Does.take hh (.op s .sub 2 6 2)).bound,?_⟩
    change alu .sub (s 6) (s 2) = _
    rw [subEq,h6,h2]
    exact (minusOne (a/(d+1))).2

theorem signedDivSpec (hx : Width.Small R x) (hy : Width.Small R y) (hp : 0 < y)
    (hw : 2*R+2 ≤ w) (z : Word w) (s : Bank w)
    (h0 : s 0 = (x:Word w)) (h1 : s 1 = (y:Word w))
    (h4 : s 4 = (R:Word w)) (h5 : s 5 = ((w-1:ℕ):Word w)) :
    ∃ t, Bound z signedDiv s t (12*(R+1)+13) ∧ t 2 = ((x/y:ℤ):Word w) := by
  obtain ⟨a,ha,ha0,ha1,ha4,ha6,ha7⟩ := foldSpec hx (by omega) z s h0 h5
  have hd : 0 < y.toNat := by omega
  have hf : y.toNat ≤ 2^R := by
    rw [Width.Small,abs_of_pos hp] at hy
    exact_mod_cast (show (y.toNat:ℤ) ≤ 2^R by omega)
  have he : a 1 = (y.toNat:Word w) := by rw [ha1,h1,← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
  have hg : y.toNat*2^R < 2^w := by
    refine (Nat.mul_le_mul_right _ hf).trans_lt ?_
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hu := payloadBound hx
  have hv : (a 0).val = payload x := by
    rw [ha0,valNat (hu.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega : R < w)))]
  have ht : (a 0).val < 2*(y.toNat*2^R) := by
    have := Nat.le_mul_of_pos_left (2^R) hd
    have : 0 < (2:ℕ)^R := by positivity
    omega
  obtain ⟨b,hb,hk,hb2⟩ := quotientSpec z a hd (by omega : R < w) he (ha4.trans h4) hg ht
  rw [hv] at hb2
  have hb7 : signFlag b ↔ 0 ≤ x := by unfold signFlag; rw [hk.2.2]; exact ha7
  obtain ⟨t,ht',he'⟩ := adjustSpec hp z b hb2 (hk.2.1.trans ha6) hb7
  exact ⟨t,(ha.seq (hb.seq ht')).up (by omega),he'⟩

