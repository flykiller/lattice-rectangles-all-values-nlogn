import FastStoreDigits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec
variable {b : ℕ → ℕ}

theorem vecWord {v : VecZ} (h : Bounded L v) :
    Enclosed (2^L+2) (Codec.vec.pack v) :=
  Enclosed.cons (Enclosed.single ((absNat h.2).trans (Nat.le_succ _)) (Nat.succ_pos _))
    ((absNat h.1).trans (by omega))

theorem vecColumn {v : Fin k → VecZ} (h : ∀ i, Bounded L (v i)) :
    Enclosed (Enclosed.cost k (2^L+2)) ((Codec.vec.fixed k).pack v) :=
  Enclosed.tab (d := Codec.vec) (f := v) (fun i ↦ vecWord (h i)) le_rfl

theorem singleVec {v : ℕ → VecZ} (hb : Linear b)
    (h : ∀ N, 2^32 ≤ N → Bounded (b N) (v N)) : Family Codec.vec v :=
  ⟨_,hb.power.add (LogWidth.fixed 2),fun N hn ↦ vecWord (h N hn)⟩

theorem columns {v : ℕ → Fin k → VecZ} (hb : Linear b)
    (h : ∀ N, 2^32 ≤ N → ∀ i, Bounded (b N) (v N i)) :
    Family (Codec.vec.fixed k) v :=
  ⟨_,cost (LogWidth.fixed _) (hb.power.add (LogWidth.fixed 2)),fun N hn ↦
    vecColumn (h N hn)⟩

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
