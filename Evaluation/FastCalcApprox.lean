import FastCalcPacket
import FastSingleCore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {a b : α → ℕ} {u v : α → Digits.Code} {z : α → VecZ}

def Shift (E : α → ι → ℤ) (b : α → ℕ) := Z E (fun x ↦ 2^b x)

theorem Shift.val (h : Shift E b) : Z E (fun x ↦ 2^b x) := h

theorem Shift.const (k : ℕ) : Shift E (fun _ ↦ k) := Z.const (2^k)

theorem Shift.add (h : Shift E a) (j : Shift E b) : Shift E (fun x ↦ a x + b x) :=
  shiftAdd h.val j.val

theorem Shift.sub (h : Shift E a) (j : Shift E b) : Shift E (fun x ↦ a x - b x) := by
  apply (Z.select (h.val.lt j.val) (Z.const 1) (h.val.div j.val)).eq
  intro x
  dsimp only
  by_cases e : a x < b x
  · rw [ite_eq_left ((pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mpr e),
      Nat.sub_eq_zero_of_le e.le,pow_zero]
  · have l := le_of_not_gt e
    rw [ite_eq_right (mt (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp e)]
    have t : (2:ℤ)^(a x) = 2^(a x - b x)*2^(b x) := by rw [← pow_add,Nat.sub_add_cancel l]
    rw [t,Int.mul_ediv_cancel _ (by positivity)]

/-- Produces an approximation for each requested precision whose dyadic
    unit is available. Internal requests use only fixed extra shifts. -/
def Approx (E : α → ι → ℤ) (u : α → Digits.Code) :=
  ∀ b, Shift E b → V E (fun x ↦ (u x).eval (b x))

theorem V.recipDigit (t : V E z) (ha : Shift E a) (hb : Shift E b) :
    V E (fun x ↦ Digits.recipZ (a x) (b x) (z x)) := by
  have den := (t.re.pow 2).add (t.im.pow 2)
  have f := (hb.add ha).val
  exact ⟨(t.re.mul f).round den,(t.im.neg.mul f).round den⟩

namespace Approx

theorem number (h : Num E n) : Approx E (fun x ↦ Digits.num (n x)) :=
  fun _ hb ↦ ⟨h.val.mul hb.val,Z.const 0⟩

theorem frozen (t : V E z) (ha : Shift E a) :
    Approx E (fun x ↦ Single.frozen (a x) (z x)) :=
  fun _ hb ↦ t.shrink (ha.sub hb).val

theorem neg (t : Approx E u) : Approx E (fun x ↦ Digits.neg (u x)) :=
  fun _ hb ↦ (t _ hb).neg

theorem add (t : Approx E u) (j : Approx E v) :
    Approx E (fun x ↦ Digits.add (u x) (v x)) := by
  intro l hl
  have h := hl.add (Shift.const 3)
  exact ((t _ h).add (j _ h)).shrink (Z.const (2^3))

theorem sub (t : Approx E u) (j : Approx E v) :
    Approx E (fun x ↦ Digits.sub (u x) (v x)) := t.add j.neg

theorem mul (t : Approx E u) (j : Approx E v)
    (h : Shift E (fun x ↦ extra ((u x).bound+(v x).bound+1))) :
    Approx E (fun x ↦ Digits.mul (u x) (v x)) := by
  intro l hl
  have f := hl.add h
  exact ((t _ f).mul (j _ f)).shrink (h.add f).val

theorem inv (t : Approx E u) (h : Shift E (fun x ↦ extra (2*n x*n x))) :
    Approx E (fun x ↦ Digits.inv (n x) (u x)) :=
  fun _ hb ↦ (t _ (hb.add h)).recipDigit hb (hb.add h)

end Approx

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
