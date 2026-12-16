import FastPrepLarge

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

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Writer.supply {d : Codec γ} {f' : ℕ → γ}
    (h : Writer (X.before n) (fun x ↦ d.pack (f' (X.N x))) t)
    (loc : X.Located n (fun x ↦ (d.pack (f' (X.N x))).length))
    (hb : BSize.Family d f') :
    X.Supplies n d (fun x ↦ f' (X.N x)) t :=
  ⟨h.save loc,loc.writtenView hb⟩

end Frame
namespace SeriesWork.Points
variable {W : World α}

theorem pointWriter (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Writer W (fun x ↦ Codec.points.pack (Radial.points (W.N x)))
      (fun x ↦ 20*(W.N x+1)*precision (W.N x)) := by
  apply Frame.Writer.onLarge
  have h := writer (W := Frame.big W) (World.pullNum hn Subtype.val)
    (World.pullNum hr Subtype.val) (fun x ↦ x.property)
  exact h.bound (fun _ hx ↦ time hx)

theorem supply (h : X.HasRoot) (hp : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x)
    (l : X.Located n (fun x ↦ (Codec.points.pack (Radial.points (X.N x))).length)) :
    X.Supplies n Codec.points (fun x ↦ Radial.points (X.N x))
      (fun x ↦ 20*(X.N x+1)*precision (X.N x)) :=
  (pointWriter (W := X.before n) (X.beforeInput n) (h.atDirectory hp)).supply
    (f' := Radial.points) l (BSize.magBound.pair BSize.rotBound)

end SeriesWork.Points
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
