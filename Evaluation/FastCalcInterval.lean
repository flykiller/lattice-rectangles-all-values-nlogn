import FastCalcSide
import FastQueryCore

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
variable {N s a b c l r j leaf box : α → ℕ} {k q : ℕ} {h : Fin k → Fin Nodal.orders}
variable {u : α → Interp.Bank k} {T : α → Single.Bank} {R : α → Regular.Bank}
variable {G : α → Fields.Bank} {src : α → Interp.Input × Interp.Input}

def result (h : Fin k → Fin Nodal.orders) (q N s a b c j l r leaf box : ℕ)
    (u : Interp.Bank k) (T : Single.Bank) (R : Regular.Bank) (G : Fields.Bank)
    (w p : Bool) (src : Interp.Input × Interp.Input) : Fraction :=
  let v := Interp.runWith k h N s a b (c+1) p u src
  let z := Single.applyBoth N s N.sqrt c w p T v
  Direct.checked l r (fun _ ↦ Online.finishQuery k q N s j l r leaf box w p R G z)

theorem F.checked {v : α → Fraction} (d : F E v) (i : Num E l) (j : Num E r) :
    F E (fun x ↦ Direct.checked (l x) (r x) (fun _ ↦ v x)) := by
  apply (F.select (j.val.lt i.val) (F.const ⟨0,0,1⟩) d.canonical).eq
  intro x
  by_cases h : l x ≤ r x
  · simp [Direct.checked,h,not_lt.mpr h,Direct.positive,Interp.canonical]
  · simp [Direct.checked,h,lt_of_not_ge h]

theorem interval (t : FinishInputs E q N s a b c j leaf box u T R G)
    (i : Num E l) (j' : Num E r)
    (hi : Endpoint E h q N s T (fun x ↦ (src x).1))
    (lo : Endpoint E h q N s T (fun x ↦ (src x).2)) (w p : Bool) :
    F E (fun x ↦ result h q (N x) (s x) (a x) (b x) (c x) (j x) (l x) (r x)
      (leaf x) (box x) (u x) (T x) (R x) (G x) w p (src x)) := by
  have x := hi.value j' t w p
  have y := lo.value (i.sub (Num.const 1)) t w p
  exact (x.minus y).checked i j'

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
