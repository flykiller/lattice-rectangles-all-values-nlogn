import FastPrepTrim

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 85000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Weights
open Transfer (I NodesZ)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line Transfer.entry

variable {W : World α} {ι : Type} {E : α → ι → ℤ}
variable {rows : α → Transfer.Weights} {nodes : α → NodesZ} {b : α → ℕ}

theorem column (W : World α) (j : I) (i : I) :
    Z W.env (fun _ ↦ (Catalogue.makeLine Catalogue.columns j.val).num i) ∧
    Num W.env (fun _ ↦ (Catalogue.makeLine Catalogue.columns j.val).den) ∧
    ((Catalogue.makeLine Catalogue.columns j.val).num i:ℂ) /
      (Catalogue.makeLine Catalogue.columns j.val).den =
      (Lagrange.basis Finset.univ Far.Wide.fixed i).coeff j.val := by
  rw [Catalogue.makeLineEq]
  exact ⟨Z.const _,Num.const _,Transfer.lineEq _ _⟩

theorem prepared (h : Num W.env p) (hi : ∀ x, p x < 94)
    (hb : Shift W.env b) (hu : Num W.env W.N)
    (hv : ∀ i, V W.env (fun x ↦ nodes x i)) :
    let r := fun x ↦ Transfer.compute (Catalogue.makeLine Catalogue.columns) (b x)
        (coeffBits (W.N x)+2) (nodes x) (p x)
    W.Reads (fun x ↦ (r x).1) ∧ W.Reads (fun x ↦ (r x).2) ∧
      ∀ x, unpack (coeffBits (W.N x)+2) (r x) =
        Line.trim (W.N x) ((Line.transformV (Transfer.values (b x) (nodes x))).coeff (p x)) := by
  rw [Catalogue.makeLineEq]
  have hw := (Scale.coeffUnit hu).add (Shift.const 2)
  have he := (lookup h hi).compute (p := p) (A := Transfer.line) hb hw hv
  exact ⟨World.realize he.re,World.realize he.im,fun x ↦ Transfer.computeEq _ _ _ _⟩

end Weights
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
