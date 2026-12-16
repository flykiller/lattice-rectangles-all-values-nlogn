import FastCalcPoint
import FastPoleConvert
import FastSingleConvert

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Level Series
variable {N s a b c : α → ℕ} {k : ℕ} {h : Fin k → Fin Nodal.orders}
variable {u : α → Interp.Bank k} {T : α → Single.Bank} {R : α → Regular.Bank}
variable {job : α → RowOutput}

def Flag (E : α → ι → ℤ) (t : α → Bool) : Prop :=
  Z E (fun x ↦ if t x then 1 else 0)

structure JobInputs (E : α → ι → ℤ) (N s a b c : α → ℕ) (u : α → Interp.Bank k)
    (T : α → Single.Bank) (R : α → Regular.Bank) : Prop where
  grid : Grid E N s
  precision : Shift E a
  row : Shift E b
  term : Shift E c
  scale : PointScale E N (fun x ↦ Single.bits (N x).sqrt (c x))
  rotation : Rotations E u
  coeff : Coeff E k R

/-- Two flags and the fields read in each branch. The unused branch
    may be padded, so the layout is independent of the selected job. -/
def JobData (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders) (N s : α → ℕ)
    (T : α → Single.Bank) (job : α → RowOutput) : Prop :=
  ∃ (active row : α → Bool) (i : α → ℕ) (r : α → Row) (v : α → RowData),
    (∀ x, job x = if active x then
      (if row x then .row (r x) (v x) else .one (i x)) else .empty) ∧
    Flag E active ∧ Flag E row ∧ Num E i ∧ PointSource E N s i T ∧
    LineData E r ∧ Powers E k (fun x ↦ (v x).powers) ∧
    PacketData E h (fun x ↦ (v x).first) ∧ PacketData E h (fun x ↦ (v x).second)

def jobValue (h : Fin k → Fin Nodal.orders) (N s a b c : ℕ) (u : Interp.Bank k)
    (T : Single.Bank) (R : Regular.Bank) (w p : Bool) (j : RowOutput) :=
  let v := Interp.convertRow k h N s a b (c+1) p u j
  Regular.row k N s w p R (Single.finish N s N.sqrt c w p T v)

theorem JobData.value (d : JobData E h N s T job) (j : JobInputs E N s a b c u T R)
    (w p : Bool) :
    F E (fun x ↦ jobValue h (N x) (s x) (a x) (b x) (c x) (u x) (T x) (R x) w p (job x)) := by
  obtain ⟨active,row,i,r,v,he,ha,hr,hi,hp,hl,hv,h1,h2⟩ := d
  have t := scalar j.grid hi j.scale hp w p
  have hc := (j.term.add (Shift.const 1)).val
  have l := h2.value j.grid j.precision.val j.row.val hc j.rotation hl 2 p
  have z := h1.value j.grid j.precision.val j.row.val hc j.rotation hl 1 p
  have r₀ := j.coeff.row j.grid hl hv l.out z.out w p
  apply (F.select ha (F.select hr r₀ t) (F.const ⟨0,0,1⟩)).eq
  intro x
  rw [he x]
  cases active x <;> cases row x <;> rfl

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
