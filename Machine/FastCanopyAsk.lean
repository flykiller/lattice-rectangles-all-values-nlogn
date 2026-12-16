import FastCanopyLookup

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
namespace Lookup
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  LeafBank.material RadialNode.nodes Radial.points RegData.sample queryTree
  RadialNode.prepare Calc.answer
variable {S J A B : α → ℕ}

theorem kernel (W : World α) :
    Route.Prepared W.N (fun x ↦ (queryRows (W.N x)).kernel) :=
  fun _ ↦ rfl

variable (h : Tapes.Present W Assembly.whole)
variable (hs : Num W.env S) (ha : Num W.env A) (hb : Num W.env B)
include h hs ha hb

theorem interval (w p : Bool) :
    let data := fun x ↦ Calc.samples (W.N x) (S x) (A x) (B x) w p
    Calc.Endpoint W.env id Build.Q W.N S (fun x ↦ Radial.points (W.N x)) (fun x ↦ (data x).1) ∧
    Calc.Endpoint W.env id Build.Q W.N S (fun x ↦ Radial.points (W.N x)) (fun x ↦ (data x).2) := by
  exact Route.interval (sizes h hs) (tree h w p) (fun x ↦ Directory.short _ w p)
    (points h) (rows h) (kernel W) ha hb p id Build.Q

theorem sources : Calc.Sources W.env W.N S A B :=
  ⟨(sizes h hs).grid,ha,hb,seeds h,fun w p ↦ (interval h hs ha hb w p).1,
    fun w p ↦ (interval h hs ha hb w p).2⟩

theorem ask (w p : Bool) :
    Calc.F W.env (fun x ↦ Direct.query (RadialNode.prepare (W.N x)) (S x) (A x) (B x) w p) :=
  ((sources h hs ha hb).loaded w p).direct

end Lookup
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
