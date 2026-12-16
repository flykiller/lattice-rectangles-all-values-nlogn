import FastCalcPart
import FastCalcLeaf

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
variable {N s a b c e j leaf box : α → ℕ} {k q : ℕ} {h : Fin k → Fin Nodal.orders}
variable {u : α → Interp.Bank k} {T : α → Single.Bank} {R : α → Regular.Bank}
variable {G : α → Fields.Bank} {src : α → Interp.Input}

structure FinishInputs (E : α → ι → ℤ) (q : ℕ) (N s a b c j leaf box : α → ℕ)
    (u : α → Interp.Bank k) (T : α → Single.Bank) (R : α → Regular.Bank)
    (G : α → Fields.Bank) : Prop where
  jobs : JobInputs E N s a b c u T R
  farScale : Shift E j
  leafScale : Shift E leaf
  boxScale : Shift E box
  fields : FieldData E k G

def Endpoint (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders) (q : ℕ)
    (N s : α → ℕ) (T : α → Single.Bank) (src : α → Interp.Input) : Prop :=
  ∃ (active : α → Bool) (z : α → Bundle) (rows : α → RowsOut),
    (∀ x, src x = if active x then some (z x,rows x) else none) ∧ Flag E active ∧
    PartData E k q (fun x ↦ (z x).high) ∧ PartData E k q (fun x ↦ (z x).mid) ∧
    PartData E k q (fun x ↦ (z x).low) ∧ SliceData E k (fun x ↦ (z x).tail) ∧
    JobData E h N s T (fun x ↦ (rows x).high) ∧ JobData E h N s T (fun x ↦ (rows x).mid) ∧
    JobData E h N s T (fun x ↦ (rows x).low) ∧ JobData E h N s T (fun x ↦ (rows x).tail)

def endValue (h : Fin k → Fin Nodal.orders) (q N s a b c j e leaf box : ℕ)
    (u : Interp.Bank k) (T : Single.Bank) (R : Regular.Bank) (G : Fields.Bank)
    (w p : Bool) (src : Interp.Input) : Fraction :=
  let v := Interp.convertSide k h N s a b (c+1) p u src
  let z := Single.convert N s N.sqrt c w p T v
  Fields.finish k q N s box w p G (Parts.side k N s j e leaf w p R z)

theorem Endpoint.value (d : Endpoint E h q N s T src) (i : Num E e)
    (t : FinishInputs E q N s a b c j leaf box u T R G) (w p : Bool) :
    F E (fun x ↦ endValue h q (N x) (s x) (a x) (b x) (c x) (j x) (e x) (leaf x) (box x)
      (u x) (T x) (R x) (G x) w p (src x)) := by
  obtain ⟨active,z,rows,he,ha,high,mid,low,tail,r₁,r₂,r₃,r₄⟩ := d
  have g := t.jobs.grid
  obtain ⟨x₁,y₁⟩ := high.value g t.farScale t.boxScale t.fields w p
  obtain ⟨x₂,y₂⟩ := mid.value g t.farScale t.boxScale t.fields w p
  obtain ⟨x₃,y₃⟩ := low.value g t.farScale t.boxScale t.fields w p
  have x₄ := tail.leaf g i t.leafScale.val p
  have v₁ := (x₁.plus (r₁.value t.jobs w p)).plus (x₂.plus (r₂.value t.jobs w p))
  have v₂ := v₁.plus (x₃.plus (r₃.value t.jobs w p))
  have v₃ := v₂.plus (x₄.plus (r₄.value t.jobs w p))
  have total := v₃.plus ((y₁.plus y₂).plus y₃).out
  let empty := Fields.finish k q 0 0 0 w p
    ⟨⟨⟨0,0,1⟩,#[]⟩,Regular.natZ 0⟩ ⟨integer 0,none,none,none⟩
  apply (F.select ha total (F.const empty)).eq
  intro x
  rw [he x]
  cases active x <;> rfl

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
