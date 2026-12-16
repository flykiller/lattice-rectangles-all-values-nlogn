import SharedSearch
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {A B : ℕ} {a b x y : ℤ}

-- Widths are inclusive. Denominator first, numerator second.
def gridBox (A B : ℕ) := Icc (0:ℤ) A ×ˢ Icc (0:ℤ) B
def directions (A B : ℕ) :=
  Icc (1:ℤ) (B+1) ×ˢ Icc (-(A:ℤ)-1) (A+1)
def tilt (q : VecZ) : ℝ := (q.2:ℝ)/q.1
def chooseTilt (A B : ℕ) (s : ℝ) : VecZ :=
  lastGood (sortedByZ (directions A B) tilt).toArray tilt s (1,-(A:ℤ)-1)

theorem lowTilt (A B : ℕ) : ((1,-(A:ℤ)-1) : VecZ) ∈ directions A B := by
  simp only [directions,mem_product,mem_Icc]; omega

theorem floorTilt (A B : ℕ) (s : ℝ) :
    chooseTilt A B s ∈ directions A B ∧
    ∀ q ∈ directions A B, tilt q ≤ s → tilt q ≤ tilt (chooseTilt A B s) := by
  have h := lastSpec _ tilt s (lowTilt A B)
  exact ⟨h.1,h.2.1⟩

theorem tiltUpper (A B : ℕ) (s : ℝ) :
    tilt (chooseTilt A B s) ≤ s ∨ chooseTilt A B s = (1,-(A:ℤ)-1) := by
  exact (lastSpec _ tilt s (lowTilt A B)).2.2

def score (B : ℕ) (q : VecZ) (x y : ℤ) := ((B:ℤ)+1)*(q.1*x+q.2*y)+y

theorem tiltedSign (s : ℝ) (hx : |x| ≤ (A:ℤ)) (hy : 0 < y) (hb : y ≤ (B:ℤ)) :
    0 < score B (chooseTilt A B s) x y ↔ 0 ≤ (x:ℝ)+s*y := by
  let q := chooseTilt A B s
  have ht := floorTilt A B s
  have hp : (0:ℝ) < q.1 := by exact_mod_cast (show (0:ℤ) < q.1 from (mem_Icc.mp (mem_product.mp ht.1).1).1)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hh : ((y,-x) : VecZ) ∈ directions A B := by
    have := abs_le.mp hx
    simp only [directions,mem_product,mem_Icc]
    omega
  have he : tilt (y,-x) ≤ tilt q ↔ 0 ≤ q.1*x+q.2*y := by
    simp only [tilt,Int.cast_neg,div_le_div_iff₀ hy' hp]
    rw [← Int.cast_nonneg_iff (R:=ℝ) (n:=q.1*x+q.2*y)]
    push_cast
    constructor <;> intro h <;> linarith
  have ht' : tilt (y,-x) ≤ s ↔ 0 ≤ (x:ℝ)+s*y := by
    simp only [tilt,Int.cast_neg,div_le_iff₀ hy']
    constructor <;> intro h <;> linarith
  rw [← ht']
  constructor
  · intro hs
    have hz : 0 ≤ q.1*x+q.2*y := by
      apply le_of_not_gt
      intro h
      have hh' := mul_le_mul_of_nonneg_left (show q.1*x+q.2*y ≤ -1 by omega)
        (show (0:ℤ) ≤ B+1 by omega)
      change 0 < ((B:ℤ)+1)*(q.1*x+q.2*y)+y at hs
      linarith
    rcases tiltUpper A B s with h|h
    · exact (he.mpr hz).trans h
    · change q = _ at h
      rw [h] at hz
      dsimp only at hz
      have hxy := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ y by omega) (by omega : -(A:ℤ)-1 ≤ 0)
      linarith [le_abs_self x]
  · intro hs
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (he.mp (ht.2 _ hh hs))) hy

theorem scoreZero {q : VecZ} (hq : q ∈ directions A B)
    (hy : |y| ≤ (B:ℤ)) (hz : score B q x y = 0) : x = 0 ∧ y = 0 := by
  let k := q.1*x+q.2*y
  change ((B:ℤ)+1)*k+y = 0 at hz
  have he := abs_le.mp hy
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : (0:ℤ) ≤ B+1)
      linarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (by omega : (0:ℤ) ≤ B+1)
      linarith
  rw [hk,mul_zero,zero_add] at hz
  unfold k at hk
  rw [hz,mul_zero,add_zero] at hk
  have := (mem_Icc.mp (mem_product.mp hq).1).1
  exact ⟨(mul_eq_zero.mp hk).resolve_left (by omega),hz⟩

set_option maxHeartbeats 600000 in
theorem positiveSlope (ha : 0 < a) (hx : |x| ≤ (A:ℤ)) (hy : |y| ≤ (B:ℤ))
    (h : 0 < a*x+b*y) : 0 < score B (chooseTilt A B ((b:ℝ)/a)) x y := by
  let s := (b:ℝ)/a
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have he : 0 < (x:ℝ)+s*y := by
    apply pos_of_mul_pos_right _ hp.le
    rw [show (a:ℝ)*(x+s*y) = a*x+(b:ℝ)*y by unfold s; field_simp]
    exact_mod_cast h
  rcases lt_trichotomy y 0 with hn|hn|hn
  · have hh := tiltedSign s (x:=-x) (by simpa using hx : |-x| ≤ (A:ℤ))
      (neg_pos.mpr hn) (B:=B) (by have := abs_le.mp hy; omega)
    have hz : score B (chooseTilt A B s) (-x) (-y) ≤ 0 := by
      apply le_of_not_gt
      intro hq
      have := hh.mp hq
      push_cast at this
      linarith
    have hu := scoreZero (x:=x) (floorTilt A B s).1 hy
    have hv : score B (chooseTilt A B s) x y ≠ 0 := fun h0 => hn.ne (hu h0).2
    change 0 < score B (chooseTilt A B s) x y
    rw [show score B (chooseTilt A B s) (-x) (-y) = -score B (chooseTilt A B s) x y by
      unfold score; ring] at hz
    omega
  · subst y
    simp only [Int.cast_zero,mul_zero,add_zero] at he
    have h1 : 0 < x := by exact_mod_cast he
    have h2 : (0:ℤ) < (chooseTilt A B s).1 := (mem_Icc.mp (mem_product.mp (floorTilt A B s).1).1).1
    change 0 < score B (chooseTilt A B s) x 0
    simp only [score,mul_zero,add_zero]
    exact mul_pos (by omega) (mul_pos h2 h1)
  · exact (tiltedSign s hx hn (B:=B) (abs_le.mp hy).2).mpr he.le

def directionZ (A B : ℕ) (a b : ℤ) : VecZ :=
  if a = 0 then (1,(A:ℤ)+1) else chooseTilt A B ((b:ℝ)/a)

theorem directionMem (A B : ℕ) (a b : ℤ) : directionZ A B a b ∈ directions A B := by
  rw [directionZ]; split
  · simp only [directions,mem_product,mem_Icc]; omega
  · exact (floorTilt _ _ _).1

def flipped (a b : ℤ) : Bool := decide (a < 0 ∨ (a = 0 ∧ b < 0))
def sortKey (B : ℕ) (q : VecZ) (f : Bool) (x y : ℤ) :=
  if f then -score B q x y else score B q x y

theorem proxyPos (hx : |x| ≤ (A:ℤ)) (hy : |y| ≤ (B:ℤ))
    (h : 0 < a*x+b*y) : 0 < sortKey B (directionZ A B a b) (flipped a b) x y := by
  unfold sortKey flipped directionZ
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hp := positiveSlope (a:=-a) (b:=-b) (neg_pos.mpr ha)
      (x:=-x) (y:=-y) (A:=A) (B:=B) (by simpa) (by simpa) (by simpa)
    simp only [ha.ne,ite_false,ha,true_or,decide_true,ite_true]
    rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq] at hp
    unfold score at *
    linarith
  · subst a
    simp only [zero_mul,zero_add] at h
    simp only [ite_true,lt_self_iff_false,false_or,true_and,decide_eq_true_eq,score,one_mul]
    rcases (mul_pos_iff.mp h) with ⟨hb,hy'⟩|⟨hb,hy'⟩
    · rw [ite_eq_right (not_lt.mpr hb.le)]
      have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ y by omega) (by omega : (0:ℤ) ≤ A+1)
      have := abs_le.mp hx
      exact add_pos (mul_pos (by omega) (by linarith)) hy'
    · rw [ite_eq_left hb]
      have := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) (by omega : (0:ℤ) ≤ A+1)
      have := abs_le.mp hx
      exact neg_pos.mpr (add_neg (mul_neg_of_pos_of_neg (by omega) (by linarith)) hy')
  · simp only [ha.ne',ite_false,not_lt.mpr ha.le,false_and,or_self,decide_false]
    exact positiveSlope ha hx hy h
end Rectangles.Analysis.Line
