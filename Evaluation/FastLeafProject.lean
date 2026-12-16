import FastLeafRange
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c g : ℕ} {w p : Bool}

def sumSpan (r : Fin n → Span) : Span := ⟨∑ a, (r a).lo,∑ a, (r a).hi⟩

theorem sumInside {r : Fin n → Span} {x : Fin n → ℤ} (h : ∀ a, (r a).has (x a)) :
    (sumSpan r).has (∑ a, x a) :=
  ⟨Finset.sum_le_sum fun a _ => (h a).1,Finset.sum_le_sum fun a _ => (h a).2⟩

def dotSpan (v : Fin n → Region) (y : Fin n → VecZ) : Region :=
  let u := fun a => timesSpan (v a) (y a)
  (sumSpan fun a => (u a).1,sumSpan fun a => (u a).2)

theorem dotInside {v : Fin n → Region} {x : Fin n → VecZ} (h : ∀ a, encloses (v a) (x a))
    (y : Fin n → VecZ) : encloses (dotSpan v y) (dotZ x y) := by
  have ht := fun a => timesInside (h a) (y a)
  simp only [encloses,dotZ,Prod.fst_sum,Prod.snd_sum]
  exact ⟨sumInside (fun a => (ht a).1),sumInside (fun a => (ht a).2)⟩

theorem projectMono (hn : 0 < n) (hw : 0 < m) (b c i k : ℕ) (p : Bool) :
    Monotone (projectZ b c n m i k p) := by
  intro x y he
  unfold projectZ
  dsimp only
  apply nearMono (by positivity)
  have h : (0:ℤ) ≤ if p then (i:ℤ) else 1 := by split <;> positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he h) (by positivity)) (by positivity)

def constantOn (f : ℤ → ℤ) (r : Span) : Bool := decide (f r.lo = f r.hi)

theorem constantEq {r : Span} {x y : ℤ} {f : ℤ → ℤ} (hf : Monotone f)
    (ok : constantOn f r = true) (hx : r.has x) (hy : r.has y) : f x = f y := by
  have he := of_decide_eq_true ok
  exact le_antisymm ((hf hx.2).trans (he.ge.trans (hf hy.1))) ((hf hy.2).trans (he.ge.trans (hf hx.1)))

def projects (b c m i k : ℕ) (p : Bool) (v : Fin n → Region) (y : Fin n → VecZ) :=
  let r := dotSpan v y
  let f := projectZ b c n m i k p
  constantOn f r.1 && constantOn f r.2

theorem projectSame (hn : 0 < n) (hw : 0 < m)
    {v : Fin n → Region} {x y z : Fin n → VecZ}
    (ok : projects b c m i k p v y = true)
    (hx : ∀ a, encloses (v a) (x a)) (hz : ∀ a, encloses (v a) (z a)) :
    increment b c m i k p false x y = increment b c m i k p false z y := by
  have h := projectMono hn hw b c i k p
  have hu := dotInside hx y
  have hv := dotInside hz y
  simp only [projects,Bool.and_eq_true] at ok
  obtain ⟨h₁,h₂⟩ := ok
  exact Prod.ext (constantEq h h₁ hu.1 hv.1) (constantEq h h₂ hu.2 hv.2)

