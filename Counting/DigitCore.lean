import FastSeedCode
import FastRegQuery
import SeedEngine

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


def imag : Code := ⟨1, fun B => (0,2^B)⟩
def neg (a : Code) : Code := ⟨a.bound, fun B => (-(a.eval B).1,-(a.eval B).2)⟩
def add (a b : Code) : Code :=
  ⟨a.bound+b.bound, fun B => shrink (2^3) (a.eval (B+3)+b.eval (B+3))⟩
def sub (a b : Code) := add a (neg b)

noncomputable section
structure Good (a : Code) (x : ℂ) : Prop where
  bounded : ‖x‖ ≤ a.bound
  accurate : ∀ B, ‖unpack B (a.eval B) - x‖ ≤ stepSize B

variable {a b : Code} {x y : ℂ}

theorem precisionStep (B g m : ℕ) (h : 4*m ≤ 2^g) :
    (m:ℝ) * stepSize (B+g) ≤ stepSize B/4 := by
  have hh : (4:ℝ)*m ≤ 2^g := by exact_mod_cast h
  unfold stepSize
  rw [pow_add]
  field_simp
  linarith only [hh]

theorem extraStep (B m : ℕ) : (m:ℝ)*stepSize (B+extra m) ≤ stepSize B/4 :=
  precisionStep _ _ _ ((Nat.le_add_right _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) (4*m+4)))

theorem rounded (B : ℕ) (h : ‖x-y‖ ≤ stepSize B/4) :
    ‖unpack B (encode B x) - y‖ ≤ stepSize B := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    ((add_le_add (quantTight B x) h).trans_eq (by ring))

theorem small (B : ℕ) : 0 ≤ stepSize B := by unfold stepSize; positivity

theorem goodNum (n : ℕ) : Good (num n) (n:ℂ) := by
  refine ⟨by simp [num],fun B => ?_⟩
  have he : unpack B ((num n).eval B) = (n:ℂ) := by
    apply Complex.ext <;> simp [unpack,num]
  rw [he,sub_self,norm_zero]
  exact small B

theorem goodImag : Good imag Complex.I := by
  refine ⟨by simp [imag],fun B => ?_⟩
  have he : unpack B (imag.eval B) = Complex.I := by
    apply Complex.ext <;> simp [unpack,imag]
  rw [he,sub_self,norm_zero]
  exact small B

theorem Good.negate (h : Good a x) : Good (neg a) (-x) := by
  refine ⟨by rw [norm_neg]; exact h.bounded,fun B => ?_⟩
  have he : unpack B ((neg a).eval B) = -unpack B (a.eval B) := by
    apply Complex.ext <;> simp [unpack,neg,neg_div]
  rw [he,neg_sub_neg,norm_sub_rev]
  exact h.accurate B

theorem Good.plus (h : Good a x) (q : Good b y) : Good (add a b) (x+y) := by
  refine ⟨(norm_add_le _ _).trans ?_,fun B => ?_⟩
  · simpa only [add,Nat.cast_add] using add_le_add h.bounded q.bounded
  · simp only [add,shrinkEq B,unpackAdd]
    apply rounded
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add (h.accurate _) (q.accurate _)).trans ?_)
    simpa only [Nat.cast_ofNat,two_mul] using precisionStep B 3 2 (by decide)

theorem Good.minus (h : Good a x) (q : Good b y) : Good (sub a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.plus q.negate

theorem Good.approxNorm (h : Good a x) (B : ℕ) : ‖unpack B (a.eval B)‖ ≤ a.bound+1 := by
  have hh := norm_add_le (unpack B (a.eval B)-x) x
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add ((h.accurate B).trans (stepSmall _)) h.bounded).trans_eq (add_comm _ _))

theorem Good.product (h : Good a x) (q : Good b y) : Good (mul a b) (x*y) := by
  refine ⟨?_,fun B => ?_⟩
  · rw [norm_mul]
    simpa only [mul,Nat.cast_mul] using mul_le_mul h.bounded q.bounded (norm_nonneg _) (Nat.cast_nonneg _)
  · let m := a.bound+b.bound+1
    let g := extra m
    let H := B+g
    let r := unpack H (a.eval H)
    let s := unpack H (b.eval H)
    change ‖unpack B (shrink (2^(g+H)) (times (a.eval H) (b.eval H))) - x*y‖ ≤ _
    rw [shrinkEq B,← Nat.add_assoc,timesEq]
    apply rounded
    change ‖r*s-x*y‖ ≤ _
    rw [show r*s-x*y = (r-x)*s+x*(s-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (h.accurate H) (q.approxNorm H) (norm_nonneg _) (small H))
      (mul_le_mul h.bounded (q.accurate H) (norm_nonneg _) (Nat.cast_nonneg _))).trans ?_
    refine le_trans (b:=(m:ℝ)*stepSize H) ?_ (extraStep B m)
    unfold m
    push_cast
    exact le_of_eq (by ring)

end
end Rectangles.Analysis.Digits
