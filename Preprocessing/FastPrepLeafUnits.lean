import FastPrepLeafFlags

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 144000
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

theorem widths : BSize.Linear (fun N ↦ LeafBank.keepWidth matrixBits orders N) ∧
    BSize.Linear inputBits ∧ BSize.Linear phaseBits := by
  have hn : ∀ N, 2^32 ≤ N → phaseBits N+3 ≤ WidthProof.factor*precision N :=
    fun _ h ↦ (WidthProof.sizes h).phase
  refine ⟨⟨WidthProof.factor,?_⟩,⟨WidthProof.factor,?_⟩,⟨WidthProof.factor,?_⟩⟩
  · intro N h
    apply le_trans _ (hn _ h)
    simp only [LeafBank.keepEq,keepBits,phaseBits,inputBits]
    omega
  · intro N h
    apply le_trans _ (hn _ h)
    unfold phaseBits
    omega
  · exact fun N h ↦ (Nat.le_add_right _ _).trans (hn N h)

theorem keep (g : Cubes.Grid W) :
    Shift (env W) (fun x ↦ LeafBank.keepWidth matrixBits orders (W.N x)) := by
  have ht := Scale.leaf g.input g.root matrixBits orders
  exact scalar (Scale.unitOfLinear ht widths.1).val

theorem digits (g : Cubes.Grid W) : Num W.env (fun x ↦ inputBits (W.N x)) := by
  have b := Scale.leaf g.input g.root matrixBits orders
  have v := ((b.sub (Num.const 1)).add (Num.const 3)).add (Scale.ceilLog (side g))
  exact v.eq (fun x ↦ LeafBank.inputEq _)

theorem input (g : Cubes.Grid W) : Shift (env W) (fun x ↦ inputBits (W.N x)) :=
  scalar (Scale.unitOfLinear (digits g) widths.2.1).val

theorem phases (g : Cubes.Grid W) : Shift (env W) (fun x ↦ phaseBits (W.N x)) := by
  have p := Scale.precisionAt g.input
  have h := (digits g).add ((Num.const 8).add ((Num.const 2).mul p))
  exact scalar (Scale.unitOfLinear h widths.2.2).val

theorem inWidth (g : Cubes.Grid W) :
    Shift (env W) (fun x ↦ LeafBank.inputWidth matrixBits orders (W.N x)) :=
  (input g).val.eq (by intro; simp only [LeafBank.inputEq])

theorem phaseWidth (g : Cubes.Grid W) :
    Shift (env W) (fun x ↦ LeafBank.phaseWidth matrixBits orders (W.N x)) :=
  (phases g).val.eq (by intro; simp only [LeafBank.phaseEq])

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
