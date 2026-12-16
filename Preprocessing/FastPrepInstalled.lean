import FastPrepView

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

namespace Frame
open World.Directory

def Installed (X : Frame α) :=
  X.Contains (fun x ↦ divisionSpace (X.N x)) (fun x ↦ words (X.N x))

theorem Installed.valid (h : X.Installed) (hs : X.Sound x)
    (hr : Ready (X.space x) (X.N x) s M) (hm : X.Matches x M) :
    Valid (X.space x) (X.N x) M := by
  refine ⟨hr.tables,?_⟩
  intro i z he
  have hh := h.high x hs
  have hl := h.low x hs
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  have hb : divisionSpace (X.N x)+i < X.space x := by omega
  exact ⟨hb,by rw [hm.data _ (by omega) hb,h.same x hs i z he]⟩

theorem installed (X : Frame α) (he : ∀ x, X.Sound x → extent (X.N x) ≤ X.space x) :
    (X.after (fun x ↦ divisionSpace (X.N x)) (fun x ↦ words (X.N x))).Installed :=
  contains _ _ _ (fun x _ ↦ le_trans (Nat.le_add_right _ _) (baseBelow (X.N x))) he

theorem Saves.ready (h : X.Saves (fun x ↦ divisionSpace (X.N x))
    (fun x ↦ words (X.N x)) t) (he : ∀ x, X.Sound x → extent (X.N x) ≤ X.space x) :
    ∃ V, X.Builds V t ∧ (X.change V).Installed :=
  ⟨_,h,installed X he⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
