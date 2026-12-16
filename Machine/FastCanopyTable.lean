import FastCanopyMeshCost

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Coarse
open Panel
variable {g : ℕ} {I J R L' : α → ℕ}

def entry (N g i j r : ℕ) := Line.both fun b ↦ record N g i j b r
def twin := layout.pair layout
def table (g : ℕ) := (Mesh.layout twin default).via (fun N ↦
  Mesh.matrix (side N (coarse N)) (cols N (coarse N)) (terms g) (entry N g))

def ticks (N : ℕ) := time N + time N + 1
def ticksBound (g : ℕ) := Mesh.factor (terms g) 59 * (siteFactor 1 * 2)

theorem tableMeasure (g : ℕ) : Measured (table g) :=
  Measured.via (Mesh.measure (Measured.pair measure _) _) _

theorem dimension (h : Cook.Inputs W) : Num W.env (fun x ↦ side (W.N x) (coarse (W.N x))) :=
  (((Num.const 2).mul h.root).div h.coarseStride).add (Num.const 1)

theorem arcDimension (h : Cook.Inputs W) : Num W.env (fun x ↦ cols (W.N x) (coarse (W.N x))) :=
  (((Num.const 2).mul h.offset).div h.coarseArc).add (Num.const 1)

theorem cellCost (hn : 2^32 ≤ N) : ticks N ≤ 59*(precision N*N.sqrt) := by
  have ha := Nat.le_mul_of_pos_left N.sqrt (precisionPos N)
  have := Nat.sqrt_pos.mpr (by omega : 0 < N)
  unfold ticks time Bins.Sum.time
  rw [Nat.add_mul]
  omega

theorem sizeCost (hn : 2^32 ≤ N) (g : ℕ) :
    Mesh.cost (side N (coarse N)) (cols N (coarse N)) (terms g) (ticks N) ≤ ticksBound g*N := by
  have hs := Panel.coarseBound N 1
  rw [pow_one,Panel.sites,Nat.mul_assoc] at hs
  have hu : N+1 ≤ 2*N := by omega
  have hr := Nat.mul_pos (precisionPos N) (Nat.sqrt_pos.mpr (by omega : 0 < N))
  refine Mesh.budget (sidePos ..) (colsPos ..) hr (cellCost hn) ?_
  rw [Nat.mul_assoc (siteFactor 1) 2 N]
  exact hs.trans (Nat.mul_le_mul_left _ hu)

theorem tableSpace (g : ℕ) : Tapes.LinearSpace (table g) := by
  refine ⟨ticksBound g,fun N hn ↦ le_trans ?_ (sizeCost hn g)⟩
  apply Mesh.size (f:=entry N g) (E:=twin) (z:=default)
  intro i j r
  simp only [entry,Line.both,twin,Codec.pairLength,words,ticks,time,Bins.Sum.time]
  omega

theorem tableIssue (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g)) :
    Issued W (fun x ↦ (table g).pack (W.N x))
      (fun x ↦ Mesh.cost (side (W.N x) (coarse (W.N x))) (cols (W.N x) (coarse (W.N x))) (terms g) (ticks (W.N x))) := by
  refine Mesh.issue (E:=twin) (z:=default) (f:=fun x ↦ entry (W.N x) g)
    (t:=fun x ↦ ticks (W.N x)) (Measured.pair measure _) (dimension h) (arcDimension h) ?_
  intro β U q i j r v hi hj hr _ _ hu
  have ht (b : Bool) := issue (h.extend v) (a.extend v) hi hj hr hu b
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at ht
  exact Issued.pair measure (ht false) (ht true)

theorem tableTotal (h : Cook.Inputs W) (a : Tapes.Present W (Cook.window g)) :
    Issued.Total W (table g) :=
  Issued.total (tableIssue h a) (ticksBound g) (fun _ hx ↦
    (sizeCost hx g).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (precisionPos _))))

end Coarse
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
