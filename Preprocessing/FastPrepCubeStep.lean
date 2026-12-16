import FastPrepCubeColumn

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 145000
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

variable {vec : α → Words.Vector}

theorem advance (g : Indices W a' i' j') (hn : Num W.env W.N)
    (hk : Num W.env k') (hl : l = 1 ∨ l = 2) (w : Bool) (prev : Codec.column.view W vec) :
    Frame.Values W (fun x ↦ Codec.column.pack (CyclicRow.advance orders (W.N x) (a' x)
      (i' x) (j' x) l rfl w (k' x) (vec x))) := by
  apply Frame.Values.column
  intro t
  have v : V W.env (fun x ↦ vec x t) := prev t
  have a : V (env W) (fun x ↦ vec x t) := ⟨scalar v.re,scalar v.im⟩
  have b := Algebraic.sample hn g.scale g.scaleLe g.left g.right (hk.add (Num.const 1)) t hl w
  apply (a.add b).eq
  intro x
  simp only [CyclicRow.advance,tabGet _ _ t.isLt,Fin.eta]

theorem first (W : World α) (a' i' j' : α → ℕ) (l : ℕ) (w : Bool) :
    Frame.Writer W (fun x ↦ Codec.column.pack ((col W a' i' j' l w x).getD 0 0))
      (fun x ↦ precision (W.N x)) := by
  apply (Frame.Values.const W (Codec.column.pack 0)).writer.eq
  intro x
  rw [col,CyclicRow.column,(Build.fillSpec ..).1,Frame.scanZero]

theorem stream (g : Indices W a' i' j') (hn : Num W.env W.N)
    (hr : Num W.env (fun x ↦ (W.N x).sqrt)) (hl : l = 1 ∨ l = 2) (w : Bool) :
    Frame.Stream W Codec.column 0 (col W a' i' j' l w) (fun x ↦ precision (W.N x)) := by
  refine ⟨(hr.add (Num.const 1)).eq (fun x ↦ (size ..).symm),small g hl w,first ..,?_⟩
  intro β U q i v hi ht hv
  have ht' := (v.number hn).eq (fun y ↦ (v.size y).symm)
  have f := (advance (g.extend v) ht' hi hl w hv).writer
  refine (f.eq ?_).bound ?_
  · intro y
    have hu := ht y
    rw [size] at hu
    rw [v.size]
    simp only [col,CyclicRow.column,(Build.fillSpec ..).1,Frame.scanNext _ _ (Nat.le_of_lt_succ hu)]
  · intro y _
    rw [v.size]
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
