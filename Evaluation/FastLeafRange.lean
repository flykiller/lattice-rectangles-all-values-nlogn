import FastLeafDirected
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c g : ℕ} {w p : Bool}

structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Span.has (r : Span) (x : ℤ) := r.lo ≤ x ∧ x ≤ r.hi
def span (g : ℕ) (x : ℤ) : Span :=
  ⟨nearest (x-1) (2^g),nearest (x+1) (2^g)⟩

theorem nearMono {x y z : ℤ} (hz : 0 < z) (h : x ≤ y) :
    nearest x z ≤ nearest y z := by
  rw [nearestEq _ _ hz,nearestEq _ _ hz,round_eq,round_eq]
  exact Int.floor_mono (add_le_add (div_le_div_of_nonneg_right
    (by exact_mod_cast h : (x:ℝ) ≤ y) (by positivity)) le_rfl)

theorem spanMid (g : ℕ) (x : ℤ) : (span g x).has (nearest x (2^g)) :=
  ⟨nearMono (by positivity) (by omega),nearMono (by positivity) (by omega)⟩

theorem spanRound {x : ℝ} {v : ℤ}
    (h : |(v:ℝ)/2^(b+g)-x| ≤ stepSize (b+g)) :
    (span g v).has (round (x*2^b)) := by
  have hd : (0:ℝ) < 2^(b+g) := by positivity
  rw [stepSize,← one_div,abs_le] at h
  have h₁ := (le_div_iff₀ hd).mp h.2
  have h₂ := (le_div_iff₀ hd).mp (show x-(v:ℝ)/2^(b+g) ≤ 1/2^(b+g) by linarith only [h.1])
  rw [sub_mul,div_mul_cancel₀ _ hd.ne',pow_add] at h₁ h₂
  have ht : (0:ℝ) < 2^g := by positivity
  simp only [Span.has,span,nearestEq _ _ (by positivity : 0 < (2:ℤ)^g),round_eq]
  push_cast
  constructor
  · apply Int.floor_mono
    gcongr
    apply (div_le_iff₀ ht).mpr
    linarith only [h₁]
  · apply Int.floor_mono
    gcongr
    apply (le_div_iff₀ ht).mpr
    linarith only [h₂]

abbrev Region := Span × Span
def encloses (r : Region) (v : VecZ) := r.1.has v.1 ∧ r.2.has v.2
def region (b g : ℕ) (u : Code) : Region :=
  let v := u.eval (b+g)
  (span g v.1,span g v.2)

theorem regionMid (b g : ℕ) (u : Code) :
    encloses (region b g u) (probe b g u).1 := ⟨spanMid ..,spanMid ..⟩

theorem regionExact {z : ℂ} {u : Code} (h : Good u z) (b g : ℕ) :
    encloses (region b g u) (encode b z) := by
  have he := h.accurate (b+g)
  exact ⟨spanRound ((Complex.abs_re_le_norm _).trans he),
    spanRound ((Complex.abs_im_le_norm _).trans he)⟩

def Span.scale (r : Span) (a : ℤ) : Span :=
  if 0 ≤ a then ⟨r.lo*a,r.hi*a⟩ else ⟨r.hi*a,r.lo*a⟩

theorem Span.has.scale {r : Span} {x : ℤ} (h : r.has x) (a : ℤ) :
    (r.scale a).has (x*a) := by
  unfold Span.scale
  split
  · rename_i ha
    exact ⟨mul_le_mul_of_nonneg_right h.1 ha,mul_le_mul_of_nonneg_right h.2 ha⟩
  · rename_i ha
    exact ⟨mul_le_mul_of_nonpos_right h.2 (le_of_not_ge ha),
      mul_le_mul_of_nonpos_right h.1 (le_of_not_ge ha)⟩

def Span.plus (r t : Span) : Span := ⟨r.lo+t.lo,r.hi+t.hi⟩
theorem Span.has.plus {r t : Span} {x y : ℤ} (h : r.has x) (k : t.has y) :
    (r.plus t).has (x+y) := ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

def timesSpan (r : Region) (v : VecZ) : Region :=
  ((r.1.scale v.1).plus (r.2.scale (-v.2)),(r.1.scale v.2).plus (r.2.scale v.1))

theorem timesInside {r : Region} {x : VecZ} (h : encloses r x) (v : VecZ) :
    encloses (timesSpan r v) (times x v) := by
  have he := (h.1.scale v.1).plus (h.2.scale (-v.2))
  rw [mul_neg,← sub_eq_add_neg] at he
  exact ⟨he,(h.1.scale v.2).plus (h.2.scale v.1)⟩

