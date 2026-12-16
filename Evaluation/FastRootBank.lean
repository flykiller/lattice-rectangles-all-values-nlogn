import FastSingleKernel
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}

def stride (m : ℕ) := m.sqrt+1
def height (m : ℕ) := m/stride m+1
def seed (m H step len : ℕ) :=
  makeColumn len (H+extra 3) (fun u => Digits.phase m (u*step))
def pair (H : ℕ) (u v : VecZ) :=
  Line.ZTransform.shrink (2^(extra 3+(H+extra 3))) (times u v)
def table (m H : ℕ) :=
  let r := stride m
  let lo := seed m H 1 r
  let hi := seed m H r (height m)
  Array.ofFn fun j : Fin m =>
    pair H (lo.getD (j.val%r) 0) (hi.getD (j.val/r) 0)

def splitPhase (m j : ℕ) :=
  mul (Digits.phase m (j%stride m)) (Digits.phase m (j/stride m*stride m))

theorem splitGood (hm : 0 < m) (j : ℕ) : Good (splitPhase m j) (root m ^ j) := by
  have he : root m ^ (j%stride m) * root m ^ (j/stride m*stride m) = root m ^ j := by
    rw [← pow_add,mul_comm (j/stride m),Nat.mod_add_div]
  rw [← he]
  exact (goodPhase hm _).product (goodPhase hm _)

theorem tableEq (H : ℕ) (hj : j < m) :
    (table m H).getD j 0 = (splitPhase m j).eval H := by
  have hl := Nat.mod_lt j (show 0 < stride m from Nat.succ_pos _)
  have hh : j/stride m < height m := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  simp only [table,tabGet _ _ hj,seed,columnEq _ _ _ hl,columnEq _ _ _ hh,mul_one]
  rfl

def build (N k H : ℕ) : Single.Bank :=
  let t := H + extra 3
  ⟨makeColumn (k+1) t (radial N),table (denominator N) t⟩

def exactPoint (N s i : ℕ) :=
  mul (radial N i) (splitPhase (denominator N) ((s*i)%denominator N))

theorem pointValid (hn : 2 ≤ N) (s i : ℕ) :
    Good (exactPoint N s i) (safePoint N s ^ i) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hx : ‖safePoint N 0‖ ≤ 1 := ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
  have hg : Good (radial N i) (safePoint N 0 ^ i) := by
    refine ⟨?_,(Digits.Cached.binaryGood (Digits.pointGood hn 0) hx i).accurate⟩
    rw [norm_pow]
    simpa only [radial,Nat.cast_one] using pow_le_one₀ (norm_nonneg _) hx (n:=i)
  have he : safePoint N s ^ i =
      safePoint N 0 ^ i * root (denominator N) ^ ((s*i)%denominator N) := by
    rw [← rootReduce hm, safePoint,safePoint,pow_zero,mul_one,mul_pow,← pow_mul]
    rfl
  rw [he]
  exact hg.product (splitGood hm _)

theorem readEq (N s H : ℕ) (hi : i ≤ k) :
    readPoint N s H i (build N k H) = (exactPoint N s i).eval H := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  simp only [readPoint,build,columnEq _ _ _ (Nat.lt_succ_of_le hi),tableEq _ (Nat.mod_lt (s*i) hm)]
  rfl
