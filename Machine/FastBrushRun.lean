import FastBrushCycle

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Roll
open Chunk Canopy
open Line.ZTransform (load)
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

noncomputable def archive := (Layers.bundle code).via (Layers.result rounds page)

theorem measuredArchive : Measured archive := Measured.via (Layers.measure measure) _

theorem space : Tapes.LinearSpace archive := by
  refine ⟨1813,fun N hn ↦ ?_⟩
  change ((Layers.bundle code).pack (rounds N,page N (rounds N),page N (rounds N))).length ≤ _
  rw [Layers.bundleWidth,pageSize]
  have := bound hn
  omega

theorem plan (h : Cook.Inputs W) (data : Ledger.Supplied W) :
    Layers.Plan W code (fun x ↦ rounds (W.N x)) (fun x ↦ page (W.N x))
      (fun x _ ↦ ticks (W.N x)) := by
  refine ⟨Numbers.count h,(measured h).eq (fun _ ↦ (pageSize _ _).symm),
    fun _ _ _ ↦ by rw [pageSize,pageSize], compact h,?_⟩
  intro β U q b v hb _ u
  have g := u.eq (b:=fun y ↦ page (U.N y) (b y)) (fun y ↦ by rw [v.size])
  have he := (move (h.extend v) (data.extend v) hb g).emit
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at he
  exact he

theorem cycleTime (hn : 2^32 ≤ N) : 2*initial N+4+
    rounds N*(ticks N+2*(code.pack (page N 0)).length+4) ≤ 153000*(N*precision N) := by
  have hl := bound hn
  have hz := Portion.ticksBound hn
  have hm := Cook.Phases.mainSize _ hn
  have hw : ticks N+2*(code.pack (page N 0)).length+4 ≤ 9311*N := by
    rw [pageSize,ticks,Temp.price,Portion.capacity,cost,time]
    omega
  have hu := Nat.mul_le_mul_left (rounds N) hw
  rw [show rounds N * (9311*N) = 148976*(N*precision N) by unfold rounds;ring] at hu
  have := Nat.le_mul_of_pos_right N (precisionPos N)
  rw [initial,Portion.capacity,cost,time]
  omega

theorem run (h : Cook.Inputs W) (data : Ledger.Supplied W) :
    Issued.Total W archive :=
  Issued.total (Cycle.run (plan h data) (start h).emit) 153000 (fun _ hx ↦ cycleTime hx)

noncomputable def solved := Canopy.complete.both archive

theorem recipe : Arena.Recipe solved :=
  Issued.chain Canopy.assembled measuredArchive space (fun h a ↦ run h (Canopy.unpack h a).groups)

theorem last (u : Tapes.Present W archive) :
    Packed W code (fun x ↦ page (W.N x) (rounds (W.N x))) :=
  Layers.read (size:=fun x ↦ rounds (W.N x)) (A:=fun x ↦ page (W.N x)) u

end Roll
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
