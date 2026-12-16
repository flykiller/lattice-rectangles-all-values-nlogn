import FastPoleCenter
import FastPoleColumns

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open TransferWidth (Fr Scalar)
open Tensor (Cap)
variable {L N s i a g B : ℕ} {r : Row}

theorem poleIndex (h : Geometry L N s r) (hi : i ≤ N.sqrt) :
    Line.index r i ≤ 2^(3*L) := by
  have hs : Cap r.start L := h.start.trans h.size
  have ht : Cap r.step L := h.step.trans h.size
  have hu : Cap i L := hi.trans h.size
  exact (hs.plus (ht.times hu)).enlarge (by have := h.room; omega)

theorem poleWeights (h : Geometry L N s r) (hi : i ≤ N.sqrt) (p : Bool) :
    Fr (4*L) (Interp.weight N p (Line.index r i)).out ∧
    Fr (4*L) (Interp.slopeZ N p r).out := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show L ≤ 4*L by omega)
  have he := h.size.trans ht
  cases p with
  | false => exact ⟨(fitsNat (Nat.one_le_two_pow (n:=4*L))).frac,(fitsNat (Nat.zero_le _)).frac⟩
  | true =>
    exact ⟨(rational ((poleIndex h hi).trans (Nat.pow_le_pow_right (by decide) (by omega))) he h.pos).frac,
      (rational (h.step.trans he) he h.pos).frac⟩

theorem polePhase (hu : 0 < r.step) :
    (Series.rawPhase N s (denominator N) r.step r.delta).1 ≠ 0 := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  simp only [Series.rawPhase]
  exact neg_ne_zero.mpr (by positivity)

theorem poleOffset (h : Geometry L N s r) (hr : r.last ≤ N.sqrt) (hu : 0 < r.step) :
    Fr (27*L) (Series.request N s (denominator N) r).offset := by
  have hl := h.room
  let f := Series.ratio N s (denominator N) r
  let j := Series.closest f r.last
  have hp : Fr (25*L) f := (ratioFields (h.raw h.start h.base) (h.raw h.step h.delta)
    (fun he => polePhase (N:=N) (s:=s) hu (congrArg Prod.fst he))).up (by omega)
  have hj' : j ≤ 2^L := le_trans (b:=r.last) (min_le_left _ _) (hr.trans h.size)
  have hk := hp.den.prod (scalarNat hj')
  exact ⟨((hp.re.up (by omega)).sum hk).up (by omega),hp.im.up (by omega),
    hp.den.up (by omega),hp.pos⟩

theorem secondScale (hg : g ≤ 2^L) (B : ℕ) :
    Bounded (2*(7*L+3*B+35)+1) (Center.twice (Center.base g) B).second := by
  let k := extra (g*1+g*1+1)
  have hk : k ≤ L+5 := by
    have := Nat.one_le_two_pow (n:=L)
    exact extraBound (L:=L+2) (by rw [pow_add]; omega)
  have hv := centerBase hg (B+k)
  exact (shrinkWithin (hv.times hv) (by positivity : 0 < (2:ℤ)^(k+(B+k)))).up (by omega)

theorem poleScale (hl : 32 ≤ L) (hm : denominator N ≤ 2^L) (ha : a ≤ L) (d : ℕ) :
    Bounded (40*L) (Center.choose (Center.prepare N (denominator N) a) d) := by
  have hs : Center.size N (denominator N) ≤ 2^(4+L+L) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 9 ≤ 2^4) hm) hm
  rw [Center.choose]
  split
  · exact (centerScale hs (a+2)).up (by omega)
  · exact (secondScale hs (a+2)).up (by omega)

theorem poleComponent {v : VecZ} (hx : v.1 ≠ 0) (d : ℕ) : Center.component v d ≠ 0 := by
  unfold Center.component
  split
  · exact fun he => hx (congrArg Prod.fst he)
  · intro he
    have h1 : v.1*v.1-v.2*v.2 = 0 := congrArg Prod.fst he
    have h2 : v.1*v.2+v.2*v.1 = 0 := congrArg Prod.snd he
    rw [mul_comm v.2] at h2
    have hv := (mul_eq_zero.mp (show v.1*v.2 = 0 by omega)).resolve_left hx
    rw [hv,mul_zero,sub_zero] at h1
    exact mul_ne_zero hx hx h1

theorem poleInverse (hl : 32 ≤ L) (h : Geometry L N s r) (hu : 0 < r.step)
    (ha : a ≤ L) (d : ℕ) (side : Bool) :
    Fr (122*L) (Interp.inverseStep N s d a (Center.prepare N (denominator N) a) r side).out := by
  let v := Series.rawPhase N s (denominator N) r.step r.delta
  let y := if side then (-v.1,-v.2) else v
  have hv : Bounded (10*L) v := h.raw h.step h.delta
  have hy : Bounded (10*L) y := by
    unfold y; split
    · exact ⟨scalarNeg hv.1,scalarNeg hv.2⟩
    · exact hv
  have hn : y.1 ≠ 0 := by
    have hx : v.1 ≠ 0 := polePhase hu
    unfold y; split
    · exact neg_ne_zero.mpr hx
    · exact hx
  have ht : Bounded (21*L) (Center.component y d) := by
    rw [Center.component]
    split
    · exact hy.up (by omega)
    · exact (hy.times hy).up (by omega)
  have hg := recip ht (poleComponent hn d)
  have hs := ratioBound (b:=a+2) (poleScale hl h.grid ha d) (by decide : 0 < 1)
    (Nat.one_le_two_pow (n:=0)) (by omega)
  exact (hs.mul hg.frac).up (by omega)

end Rectangles.Analysis.Digits.Fast.RegularCount
