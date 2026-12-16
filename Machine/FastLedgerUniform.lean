import FastLedgerBlockRun
import FastHybrid

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

theorem methodAll (e : ℕ) : Machine.method e = .tensor := Machine.uniformMethod e

theorem forward (he : 0 < e') (u : Poles.U e') :
    Machine.Mixed.index (Machine.Mixed.tables he) u = ((Machine.Mixed.radix he).code u).val := Machine.Mixed.indexEq he _ u

theorem inverse (he : 0 < e') (i : Fin (Machine.Mixed.radix he).shape.size) :
    Machine.Mixed.read (Machine.Mixed.tables he) i.val = (Machine.Mixed.radix he).code.symm i := Machine.Mixed.readEq _ i

theorem consistent (he : 0 < e') : Machine.Mixed.Correct (Machine.Mixed.tables he) ∧
    (Machine.Mixed.tables he).dims = (layout e').dims ∧ (layout e').size = e'.totient := by
  refine ⟨Machine.Mixed.tablesCorrect he,?_,dimension he⟩
  rw [layout,dite_eq_left he]
  rfl

end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
