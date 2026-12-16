import FastCalcBox
import FastCalcJob

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Level Series Parts
variable {N s b j : α → ℕ} {k q : ℕ} {T : α → Fields.Bank}
variable {part : α → Option SmallPart}

/-- Tags, two signed far coefficients, chart data and the two finite
    families of entries needed by the interpolation stencil. -/
def PartData (E : α → ι → ℤ) (k q : ℕ) (part : α → Option SmallPart) : Prop :=
  ∃ (active box : α → Bool) (far : α → VecZ) (c : α → ChartZ)
      (v : α → Array AxisData) (tips : α → Tips),
    (∀ x, part x = if active x then some ⟨far x,
      if box x then .box (c x) (v x) (tips x) else .flat (tips x)⟩ else none) ∧
    Flag E active ∧ Flag E box ∧ V E far ∧ Chart E c ∧ Planes E k q v

theorem PartData.value (d : PartData E k q part) (g : Grid E N s)
    (hj : Shift E j) (hb : Shift E b) (t : FieldData E k T) (w p : Bool) :
    F E (fun x ↦ Parts.far (N x) (j x) (part x)) ∧
    B E (fun x ↦ Fields.contribution k q (N x) (s x) (b x) w p (T x) (boxes (part x))) := by
  obtain ⟨active,box,v,c,data,tips,he,ha,hd,hv,hc,hp⟩ := d
  constructor
  · have f₀ := F.ratio hv hj.val (g.grid.pow 94)
    apply (F.select ha f₀ (F.const (integer 0))).eq
    intro x
    rw [he x]
    cases active x <;> rfl
  · have t₀ := hp.box hb.val g hc t w p
    have z := B.const (E := E) (Regular.natZ 0)
    apply (B.select ha (B.select hd t₀ z) z).eq
    intro x
    rw [he x]
    cases active x <;> cases box x <;> rfl

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
