import FastRamAngle
import FastRamIndex
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (steps common)
attribute [local irreducible] numerator divisor common steps

def angleRatio : Block :=
  .op .shl 0 2 4 ▷ .op .bor 7 4 4 ▷ .op .add 4 4 3 ▷ .op .add 4 4 4 ▷
  .op .shl 1 6 4 ▷ quotient

theorem ratioSpec (s : Bank w) {c : ℕ} (hn : 0 < n) (hc : c ≤ 2*n)
    (hs : n ≤ 2^R) (hw : 4*steps H+40+R < w)
    (h2 : s 2 = (common H:Word w)*(c:Word w))
    (h3 : s 3 = ((10:ℕ):Word w)) (h4 : s 4 = (steps H:Word w)) (h6 : s 6 = (n:Word w)) :
    ∃ t, Bound (H:Word w) angleRatio s t (24*(steps H+10)+22) ∧
      t 2 = (Seeds.linearDigit (steps H) (common H) c n:Word w) ∧ t 7 = (steps H:Word w) := by
  obtain ⟨hl,hu,hx,hy⟩ := angleBounds H hn hc hs hw
  let a := gate s .shl 0 2 4
  let b := gate a .bor 7 4 4
  let d := gate b .add 4 4 3
  let e := gate d .add 4 4 4
  let f := gate e .shl 1 6 4
  have ha : f 0 = (numerator H c:Word w) := by
    change alu .shl (s 2) (s 4) = _
    rw [h2,h4,shiftL _ (by omega),numerator,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  have h0 : (f 0).val = (numerator H c).toNat := by
    rw [ha]
    have := valSigned hl hu
    omega
  have h7 : f 7 = (steps H:Word w) := by
    change alu .bor (s 4) (s 4) = _
    rw [copyEq,h4]
  have hf : f 4 = ((2*(steps H+10):ℕ):Word w) := by
    change alu .add (alu .add (s 4) (s 3)) (alu .add (s 4) (s 3)) = _
    rw [h4,h3,addEq,addEq,← Nat.cast_add,← Nat.cast_add,← two_mul]
  have h1 : f 1 = (divisor H n:Word w) := by
    change alu .shl (s 6) (f 4) = _
    rw [h6,hf,shiftL _ (by omega),divisor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  have hd : 0 < divisor H n := by unfold divisor; positivity
  obtain ⟨t,ht,hts,hq⟩ := quotientSpec (H:Word w) f hd (by omega) h1 hf hy (by rw [h0]; exact hx)
  refine ⟨t,?_,?_,hts.2.2.trans h7⟩
  · exact ((Does.op s .shl 0 2 4).bound.seq ((Does.op a .bor 7 4 4).bound.seq
      ((Does.op b .add 4 4 3).bound.seq ((Does.op d .add 4 4 4).bound.seq
      ((Does.op e .shl 1 6 4).bound.seq ht))))).up (by omega)
  · rw [hq,h0,← Int.cast_natCast,Int.natCast_ediv,Int.toNat_of_nonneg hl,divisor,
      Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,numerator,Seeds.linearDigit]

def install : Block :=
  .op .bor 5 2 2 ▷ .op .add 6 7 7 ▷ .one 3 ▷ .op .shl 4 3 6

def prepareAngle : Block := angleProduct ▷ angleRatio ▷ install

theorem initialSpec (s : Bank w) (h0 : s 0 = (i:Word w)) (h1 : s 1 = (n:Word w))
    (h5 : s 5 = (common H:Word w)) (hi : i ≤ n) (hn : 0 < n)
    (hs : n ≤ 2^R) (hw : 4*steps H+40+R < w) :
    ∃ t, Bound (H:Word w) prepareAngle s t (10*w+24*(steps H+10)+48) ∧
      Holds t (Seeds.start H (common H) true (2*↑(i%n)) n) ∧
      t 6 = ((2*steps H:ℕ):Word w) ∧ t 7 = (steps H:Word w) := by
  have hf : n < 2^w := hs.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨a,ha,a2,a3,a4,a6⟩ := angleProductSpec s h0 h1 h5 hi hn hf
  obtain ⟨r,hr,r2,r7⟩ := ratioSpec a hn (Nat.mul_le_mul_left 2 (Nat.mod_lt i hn).le) hs hw a2 a3 a4 a6
  let d := gate r .bor 5 2 2
  let e := gate d .add 6 7 7
  let g := set e 3 (wrap w 1)
  let t := gate g .shl 4 3 6
  have h6 : t 6 = ((2*steps H:ℕ):Word w) := by
    change alu .add (r 7) (r 7) = _
    rw [r7,addEq,← Nat.cast_add,← two_mul]
  have ht : Does (H:Word w) install r t 4 := .seq (.op ..) (.seq (.op ..) (.seq (.one ..) (.op ..)))
  refine ⟨t,(ha.seq (hr.seq ht.bound)).up (by omega),?_,h6,r7⟩
  constructor
  · change alu .shl (wrap w 1) (t 6) = Int.cast ((2:ℤ)^(2*steps H))
    rw [wrapEq,Nat.cast_one,h6,power (by omega),Int.cast_pow,Int.cast_ofNat]
  · change alu .bor (r 2) (r 2) = Int.cast (Seeds.linearDigit (steps H) (common H) (2*↑(i%n)) n)
    rw [copyEq,r2,Int.natCast_mul,Nat.cast_ofNat]

