import FastArenaRecipe

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
variable {A B : ℕ → Array VecZ} {f : α → VecZ}


def column (A : ℕ → Array VecZ) := (Codec.vec.array 0).via A

theorem columnLength (A : ℕ → Array VecZ) (N : ℕ) :
    ((column A).pack N).length = 3*(A N).size+1 := by
  change (Codec.vec.arrayWords (A N)).length = _
  rw [FixedWidth.vec.length]
  omega

theorem columnBound (h : BSize.Family (Codec.vec.array 0) A)
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N) : Tapes.Bound (column A) := by
  refine ⟨Frame.Measured.via (Frame.Measured.array FixedWidth.vec.measured 0) A,h,3*k+1,?_⟩
  intro N hn
  rw [columnLength,Nat.add_mul,Nat.mul_assoc]
  have := hs N hn
  omega

theorem access (h : Tapes.Present W (column A)) :
    Codec.vec.ArrayView W (fun x ↦ A (W.N x)) := h.via.view

theorem indexed (h : Tapes.Present W (column A)) (hi : Num W.env n) :
    V W.env (fun x ↦ (A (W.N x)).getD (n x) 0) :=
  (access h).getD hi 0

theorem fetched (h : Tapes.Present W (column A)) (hi : Num W.env n) :
    W.Reads (fun x ↦ ((A (W.N x)).getD (n x) 0).1) ∧
    W.Reads (fun x ↦ ((A (W.N x)).getD (n x) 0).2) :=
  ⟨World.realize (indexed h hi).re,World.realize (indexed h hi).im⟩

theorem nextValue (h : Tapes.Present (X.before p) (column A))
    (hi : Num (X.before p).env n) (hl : X.Located p (fun _ ↦ 2)) :
    X.Saves p (fun x ↦ Codec.vec.pack ((A (X.N x)).getD (n x) 0)) (fun _ ↦ 1) :=
  (Fields.vector (indexed h hi)).writer.save hl

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
