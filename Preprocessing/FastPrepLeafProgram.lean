import FastPrepLeafTriangle

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 114000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {d j : ℕ} {w' p' : Bool}
open Line.ZTransform
noncomputable section

def leafLen (N : ℕ) := Frame.arrLen (Short.width N+1) 9 + triLength N+1
def leafTime (N : ℕ) := 5*(Short.width N+1)+1+triangleCost N+1

theorem packed (N : ℕ) (u : LeafKey) (w : Bool) :
    Codec.leaf.pack (LeafBank.stored N w u) =
      World.join ((Codec.tips.array .empty).pack (Short.prefixes N u))
        (triCode.pack (triangle N u w)) := by
  simp only [LeafBank.stored,LeafBank.leaf]
  rfl

theorem leafSize (N : ℕ) (u : LeafKey) (w : Bool) :
    (Codec.leaf.pack (LeafBank.stored N w u)).length = leafLen N := by
  rw [packed,World.join,List.length_cons,List.length_append,triangleSize]
  change (Codec.tips.arrayWords _).length + _ + 1 = _
  rw [fixedTips.length,flagSize]
  rfl

theorem leafWriter (g : Data W P') (w : Bool) :
    Frame.Writer W (fun x ↦ Codec.leaf.pack (LeafBank.stored (W.N x) w (P' x)))
      (fun x ↦ leafTime (W.N x)) := by
  apply ((flagWriter g).join (triangleWriter g w)).eq
  intro x
  exact (packed _ _ _).symm

theorem leafNum (g : Cubes.Grid W) : Num W.env (fun x ↦ leafLen (W.N x)) := by
  have a := (side g).add (Num.const 1)
  have l := Frame.arrLenNum a (Num.const 2)
  have t := (l.add l).add (Num.const 1)
  have p := Frame.finiteNum (k := orders)
    (r' := fun x j ↦ stripLength (W.N x) j.val) (fun j ↦ Frame.arrLenNum (Num.const (j.val+1)) t)
  exact ((Frame.arrLenNum a (Num.const 9)).add p).add (Num.const 1)
end
end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
