import FastPanelParent
import FastSingleCore

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {a b : Digits.Code} {B H : ℕ}

/-- Only the requested precisions have to be backed by the stored digits. -/
structure Tracked (B : ℕ) (a : Digits.Code) (x : ℂ) : Prop where
  bounded : ‖x‖ ≤ a.bound
  accurate : ∀ i ≤ B, ‖unpack i (a.eval i) - x‖ ≤ stepSize i

namespace Tracked

theorem ofGood (h : Good a x) (B : ℕ) : Tracked B a x :=
  ⟨h.bounded,fun i _ ↦ h.accurate i⟩

theorem down (h : Tracked H a x) (ht : B ≤ H) : Tracked B a x :=
  ⟨h.bounded,fun i hi ↦ h.accurate i (hi.trans ht)⟩

theorem cap (h : Tracked B a x) (hx : ‖x‖ ≤ k) : Tracked B (limit a k) x :=
  ⟨hx,h.accurate⟩

/-- Mathematical extension used only in proofs about rounding. -/
noncomputable def ideal (B : ℕ) (a : Digits.Code) (x : ℂ) : Digits.Code :=
  ⟨a.bound,fun i ↦ if i ≤ B then a.eval i else encode i x⟩

theorem good (h : Tracked B a x) : Good (ideal B a x) x := by
  refine ⟨h.bounded,?_⟩
  intro i
  simp only [ideal]
  split
  · exact h.accurate i (by assumption)
  · exact encodeBound _ _

theorem frozen {v : VecZ} (h : ‖unpack H v - x‖ ≤ stepSize H)
    (hx : ‖x‖ ≤ k) (ht : B+2 ≤ H) : Tracked B (limit (Single.frozen H v) k) x := by
  have g : Good (⟨k,fun i ↦ encode i x⟩ : Digits.Code) x := ⟨hx,fun i ↦ encodeBound _ _⟩
  refine ⟨hx,?_⟩
  intro i hi
  have he := (Cached.storedGood g H v h).accurate i
  simpa only [Cached.stored,ite_eq_left (by omega : i+2 ≤ H),
    limit,Single.frozen] using he

theorem plus (h : Tracked (B+3) a x) (g : Tracked (B+3) b y) :
    Tracked B (Digits.add a b) (x+y) := by
  have t := h.good.plus g.good
  refine ⟨t.bounded,?_⟩
  intro i hi
  simpa only [Digits.add,ideal,ite_eq_left (by omega : i+3 ≤ B+3)] using t.accurate i

theorem minus (h : Tracked (B+3) a x) (g : Tracked (B+3) b y) :
    Tracked B (Digits.sub a b) (x-y) := by
  have t := h.good.minus g.good
  refine ⟨t.bounded,?_⟩
  intro i hi
  simpa only [Digits.sub,Digits.add,Digits.neg,ideal,
    ite_eq_left (by omega : i+3 ≤ B+3)] using t.accurate i

end Tracked

end Rectangles.Analysis.Digits.Fast.Panel
