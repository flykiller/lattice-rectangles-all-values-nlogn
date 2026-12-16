import FastCookSpaceUse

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Line.ZTransform
namespace Phases

namespace Spec.Available
variable {p : Spec} (h : Available W p)
include h

theorem makeSeed : Tapes.Makes W (seedData p) := by
  apply (Frame.Values.vector h.value).writer.emit.bound
  intro x hn
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem first : V W.env (fun x ↦ (p.states (W.N x)).getD 0 0) := by
  have hh : V W.env (fun x ↦ p.init (W.N x)) := ⟨h.seed.val,Z.const 0⟩
  apply hh.eq
  intro x
  change _ = load _ _
  rw [readState (Nat.zero_le _)]
  rfl

theorem step (s : Tapes.Present W (seedData p)) (v : Extends U W q) {i : β → ℕ}
    (hi : ∀ y, i y+1 < (p.states (W.N (q y))).size)
    (ht : V U.env (fun y ↦ (p.states (W.N (q y))).getD (i y) 0)) :
    V U.env (fun y ↦ (p.states (W.N (q y))).getD (i y+1) 0) := by
  have hv : V U.env (fun y ↦ p.ratio (W.N (q y))) := (Packed.extend s v).view
  apply ((ht.mul hv).shrink (v.scalar h.scale.val)).eq
  intro y
  have hk := hi y
  rw [statesSize] at hk
  have hu : i y+1 ≤ p.count (W.N (q y)) := by omega
  change shrink _ (times (load _ _) _) = load _ _
  rw [readState hu,advance,readState (Nat.le_of_succ_le hu)]

theorem write (s : Tapes.Present W (seedData p)) :
    Sequential W Codec.vec 0 (fun x ↦ p.states (W.N x)) (fun _ ↦ 1) := by
  refine ⟨(h.size.add (Num.const 1)).eq (fun x => (statesSize ..).symm),
    (Fields.vector h.first).writer.emit,?_⟩
  intro β U q i v _ hi ht
  exact (Fields.vector (h.step s v hi ht.view)).writer.emit

theorem makeStates (a : Small p) (s : Tapes.Present W (seedData p)) :
    Tapes.Makes W (Arena.column p.states) := by
  apply Tapes.Makes.ofLinear (k:=46)
  apply ((h.write s).emit FixedWidth.vec.measured).bound
  intro x hn
  have := a.stateSize _ hn
  omega

theorem exportTable (a : Small p) (s : Tapes.Present W (Arena.column p.states)) :
    Tapes.Makes W (Arena.column p.output) := by
  apply Arena.computedArray (h.size.eq (fun x => (exportSize ..).symm)) a.outputSize
  intro β U q i v hi hl
  apply ((Arena.indexed (s.extend v) hi).shrink (v.scalar h.offset.val)).eq
  intro y
  have hu := (hl y).trans_eq (exportSize ..)
  rw [← v.size]
  change shrink _ (load _ _) = load _ _
  rw [readExport hu,readState hu.le]

end Spec.Available
end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
