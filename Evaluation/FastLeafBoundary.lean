import FastLeafGuard
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c g : ℕ} {w p : Bool}

open Filter

def HalfAt (b : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x*2^b+1/2 = z

theorem singleEventually (x : ℝ) (b : ℕ) (hn : ¬ HalfAt b x) :
    ∀ᶠ g : ℕ in atTop, ∀ v : ℤ, |(v:ℝ)/2^(b+g)-x| ≤ stepSize (b+g) →
    (span g v).lo = (span g v).hi := by
  let y := x*2^b+1/2
  have hp : 0 < y-(⌊y⌋:ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le y) (fun h => hn ⟨_,h.symm⟩))
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop (2/(y-(⌊y⌋:ℝ)))),
    upperScalar x b] with g hg hu
  intro v hv
  have he := hu v hv
  change nearest (v-1) (2^g) = nearest (v+1) (2^g)
  apply le_antisymm (nearMono (by positivity) (by omega))
  rw [he,nearestEq _ _ (by positivity),round_eq,round_eq]
  have hh : (2:ℝ) < 2^g*(y-(⌊y⌋:ℝ)) := (div_lt_iff₀ hp).mp hg
  have hd : (0:ℝ) < 2^(b+g) := by positivity
  rw [stepSize,← one_div,abs_le] at hv
  have h₁ := (le_div_iff₀ hd).mp (show x-(v:ℝ)/2^(b+g) ≤ 1/2^(b+g) by linarith only [hv.1])
  rw [sub_mul,div_mul_cancel₀ _ hd.ne',pow_add] at h₁
  apply Int.le_floor.mpr
  push_cast
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < (2:ℝ)^g)]
  unfold y at hh
  linarith only [hh,h₁]

def Point (v : Region) := v.1.lo = v.1.hi ∧ v.2.lo = v.2.hi

theorem pointEventually {u : Code} {z : ℂ} (h : Good u z) (b : ℕ)
    (hn : ¬ (HalfAt b z.re ∨ HalfAt b z.im)) :
    ∀ᶠ g : ℕ in atTop, Point (region b g u) := by
  filter_upwards [singleEventually z.re b (not_or.mp hn).1,
    singleEventually z.im b (not_or.mp hn).2] with g hr hi
  have he := h.accurate (b+g)
  exact ⟨hr _ ((Complex.abs_re_le_norm _).trans he),
    hi _ ((Complex.abs_im_le_norm _).trans he)⟩

theorem pointTimes {v : Region} (hv : Point v) (y : VecZ) : Point (timesSpan v y) := by
  have hh (r : Span) (h : r.lo = r.hi) (a : ℤ) : (r.scale a).lo = (r.scale a).hi := by
    unfold Span.scale
    split <;> simp only [h]
  simp only [Point,timesSpan,Span.plus,hh _ hv.1,hh _ hv.2,and_self]

theorem pointProjects (b c m i k : ℕ) (p : Bool) {v : Fin n → Region}
    (hv : ∀ a, Point (v a)) (y : Fin n → VecZ) : projects b c m i k p v y = true := by
  have hh (a) := pointTimes (hv a) (y a)
  have he : Point (dotSpan v y) :=
    ⟨Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun a _ => (hh a).1,Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun a _ => (hh a).2⟩
  simp only [projects,constantOn,he.1,he.2,decide_true,Bool.and_self]

def firstFit (N : ℕ) (w : Bool) (h : ∃ g, fitsCache N g w = true) : ℕ :=
  Nat.find h

