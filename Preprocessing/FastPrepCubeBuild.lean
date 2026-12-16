import FastPrepCubePlane

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Cubes
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {w' : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  Words.rowSigned

open Cells.Setup.Frame (arrLen arrTime)
noncomputable section

theorem Grid.plane (h : Grid W) : Num W.env (fun x ↦ planeLen (W.N x)) :=
  Frame.arrLenNum h.count h.width

theorem Grid.block (h : Grid W) : Num W.env (fun x ↦ blockLen (W.N x)) :=
  Frame.arrLenNum h.count h.plane

theorem writeBlock (g : Grid W) (ha : Num W.env a') (hb : ∀ x, a' x ≤ precision (W.N x))
    (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.Writer W (fun x ↦ blocks.pack (block l w (W.N x) (a' x)))
      (fun x ↦ blockTime (W.N x)) := by
  apply Frame.Writer.bySize (e := planes) (f' := fun x ↦ plane l w (a' x))
    (c' := planeTime) (fun x ↦ planeSize l w (a' x)) g.plane g.count
  intro β U q i v hi ht
  exact writePlane (g.extend v) (v.number ha)
    (fun y ↦ by rw [v.size]; exact hb _) hi ht hl w

theorem writeCube (g : Grid W) (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.Writer W (fun x ↦ Codec.stack.pack (CyclicRow.cube orders (W.N x) l rfl w))
      (fun x ↦ totalTime (W.N x)) := by
  apply Frame.Writer.bySize (e := blocks) (f' := fun _ ↦ block l w)
    (c' := blockTime) (fun _ ↦ blockSize l w) g.block g.high
  intro β U q a v ha ht
  exact writeBlock (g.extend v) ha (fun y ↦ Nat.le_of_lt_succ (ht y)) hl w

attribute [local irreducible] CyclicRow.build

theorem build (N : ℕ) (hl : l = 1 ∨ l = 2) :
    CyclicRow.build N l = CyclicRow.tables orders N l rfl := by
  rw [CyclicRow.buildEq N hl,CyclicRow.tablesEq N hl]

theorem writeSeries (g : Grid W) (hl : l = 1 ∨ l = 2) :
    Frame.Writer W (fun x ↦ Codec.series.pack (CyclicRow.build (W.N x) l))
      (fun x ↦ totalTime (W.N x)+totalTime (W.N x)+1) := by
  apply ((writeCube g hl false).join (writeCube g hl true)).eq
  intro x
  rw [build _ hl]
  rfl

theorem seriesSize (N : ℕ) (hl : l = 1 ∨ l = 2) :
    (Codec.series.pack (CyclicRow.build N l)).length = totalLen N+totalLen N+1 := by
  rw [build _ hl]
  change (World.join (Codec.stack.pack (CyclicRow.cube orders N l rfl false))
    (Codec.stack.pack (CyclicRow.cube orders N l rfl true))).length = _
  rw [World.join,List.length_cons,List.length_append,totalSize,totalSize]

end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
