import FastPrepConstants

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt


/-- The measured bounds are the only table-dependent inputs. -/
structure Caps (W : World α) (w p : Bool) : Prop where
  rotation : Num (env W) (fun x ↦ turnBound (W.N x))
  regular : Num (env W) (fun x ↦ regBoundAt (W.N x) w)
  fields : Num (env W) (fun x ↦ fldBoundAt (W.N x) w p)

theorem Caps.adjust {w p : Bool} (h : Caps W w p) (hn : Num W.env W.N) :
    Adjusted (env W) W.N w p :=
  ⟨scalar (Scale.coeffUnit hn).val,extraShift h.rotation,extraShift h.regular,extraShift h.fields⟩

theorem seeds {w p : Bool} (h : Caps W w p) (hn : Num W.env W.N)
    (hr : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Values W (fun x ↦ Codec.commonFields.pack (W.N x)) ∧
    Frame.Values W (fun x ↦ (Codec.varying w p).pack (W.N x)) ∧
    (∀ i, V (env W) (fun x ↦ nodeSamples orders (W.N x) w i)) := by
  have t := h.adjust hn
  exact ⟨commonFields hn hr t.units.1,varying hn t,Samples.values hn w⟩

theorem seedPrograms :
    (∀ {X : Frame α} {n}, X.HasRoot →
      (∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x) →
      X.Located n (fun _ ↦ vectorWords+23) →
      Num (env (X.before n)) (fun x ↦ turnBound (X.N x)) →
      X.Supplies n Codec.commonFields X.N (fun x ↦ precision (X.N x))) ∧
    (∀ {X : Frame α} {n} (w p : Bool), X.Located n (fun _ ↦ 3*vectorWords+23) →
      Caps (X.before n) w p →
      X.Supplies n (Codec.varying w p) X.N (fun x ↦ precision (X.N x))) :=
  ⟨fun h t l r ↦ sharedProgram h t l r,
    fun _ _ l h ↦ modeProgram l h.rotation h.regular h.fields⟩

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
