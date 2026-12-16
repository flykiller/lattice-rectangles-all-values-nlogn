import FastLedgerColumnsRead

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

namespace Issued
variable {d' e' : Codec ℕ}

theorem Total.extend (h : Total W d) (v : Extends U W q) : Total U d := by
  have g : Issued U (fun y ↦ d.pack (W.N (q y))) (fun y ↦ W.N (q y)*precision (W.N (q y))) :=
    Issued.extend h v
  unfold Total
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size]
  exact g

theorem Total.next (h : Total W d) (m : Measured d)
    (step : ∀ {β : Type} {U : World β} {q : β → α},
      Extends U W q → Tapes.Present U d → Total U e) :
    Total W (d.both e) := by
  have hr := Issued.next (F:=d) (f:=W.N) (t:=fun x ↦ W.N x*precision (W.N x))
    (ys:=fun x ↦ e.pack (W.N x)) (r:=fun x ↦ W.N x*precision (W.N x)) h m (by
      intro β U q v h'
      have ha := step v (h'.eq (fun y ↦ (congrArg id (v.size y)).symm))
      unfold Total at ha
      rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at ha
      exact ha)
  apply Issued.total hr 3
  intro x hx
  have := Nat.mul_pos (by omega : 0 < W.N x) (precisionPos (W.N x))
  omega

theorem Total.both (h : Total W d) (m : Measured d) (k : Total W e) :
    Total W (d.both e) := Total.next h m (fun v _ ↦ Total.extend k v)

end Issued
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
