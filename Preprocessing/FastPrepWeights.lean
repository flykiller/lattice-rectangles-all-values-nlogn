import FastPrepCommon

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 65000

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

/-- The interpolation nodes are fixed before N. The integer weights of
    a requested row can therefore be emitted as constants of the program. -/
def encoded : Codec Transfer.Weights :=
  (Codec.unsigned.via Transfer.Weights.den).both
    ((Codec.signed.fixed 94).via Transfer.Weights.num)

theorem encodedWidth : Frame.FixedWidth encoded 191 :=
  ((Frame.FixedWidth.unsigned.via Transfer.Weights.den).pair
    ((Frame.FixedWidth.signed.fixed 94).via Transfer.Weights.num)).via (fun v ↦ (v,v))

structure Row (E : α → ι → ℤ) (rows : α → Transfer.Weights) : Prop where
  den : Num E (fun x ↦ (rows x).den)
  num : ∀ i, Z E (fun x ↦ (rows x).num i)

theorem Row.constant (r : Transfer.Weights) : Row E (fun _ ↦ r) :=
  ⟨Num.const _,fun _ ↦ Z.const _⟩

theorem Row.view (h : encoded.view W rows) : Row W.env rows := ⟨h.1,h.2⟩

theorem literals (W : World α) (xs : List ℤ) : Frame.Fields W (fun _ ↦ xs) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (Z.const x) ih

theorem table (W : World α) (j : ℕ) :
    Frame.Fields W (fun _ ↦ encoded.pack (Catalogue.makeLine Catalogue.columns j)) ∧
    Catalogue.makeLine Catalogue.columns j = Transfer.line j ∧
    0 < (Transfer.line j).den := by
  rw [Catalogue.makeLineEq]
  exact ⟨literals W _, rfl,Transfer.linePos j⟩

theorem lookup (h : Num W.env p) (hi : ∀ x, p x < k) :
    Row W.env (fun x ↦ Transfer.line (p x)) := by
  have ht := encoded.finite (Catalogue.makeLine Catalogue.columns) k h hi
  rw [Catalogue.makeLineEq] at ht
  exact Row.view ht

theorem Row.dot (h : Row E rows) (hv : ∀ i, V E (fun x ↦ nodes x i)) :
    V E (fun x ↦ Transfer.dot (rows x) (nodes x)) :=
  V.sum (u := fun x i ↦ Transfer.scaled (nodes x i) ((rows x).num i))
    (fun i ↦ ⟨(hv i).re.mul (h.num i),(hv i).im.mul (h.num i)⟩)

end Weights
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
