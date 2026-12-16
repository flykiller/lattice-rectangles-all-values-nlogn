import FastArenaProgram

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


theorem execute :
    ∃ K L B, ∀ a ≥ B, ∃ p C, 0 < C ∧ ∀ N, 2^32 ≤ N → L ≤ N →
      Delivered p Assembly.whole C K N a :=
  initial.program

theorem gatherProgram (h : Recipe (column A)) (b : BSize.Family (Codec.vec.array 0) B)
    (hs : ∀ N, 2^32 ≤ N → (B N).size ≤ k*N)
    (he : ∀ N, (B N).size = (A N).size)
    (index : ℕ → ℕ → ℕ)
    (hi : ∀ {β : Type} {U : World β} {i : β → ℕ}, Cubes.Grid U →
      Num U.env i → Num U.env (fun y ↦ index (U.N y) (i y)))
    (eq : ∀ N i, i < (B N).size → (B N).getD i 0 = (A N).getD (index N i) 0) :
    ∃ K L P, ∀ a ≥ P, ∃ p C, 0 < C ∧ ∀ N, 2^32 ≤ N → L ≤ N →
      Delivered p ((column A).both (column B)) C K N a :=
  (h.gather b hs he index hi eq).program

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
