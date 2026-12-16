import FastCalcRegular
import FastCellPeak
import FastPoleCenter

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
variable {N s : α → ℕ} {u : α → VecZ} {z : α → Fraction}

theorem V.power (t : V E u) (k : ℕ) : V E (fun x ↦ Interp.powZ (u x) k) := by
  induction k with
  | zero => exact V.const (1,0)
  | succ k ih => exact ih.mul t

theorem V.scaled (t : V E u) (a : Z E f) :
    V E (fun x ↦ Transfer.scaled (u x) (f x)) := ⟨t.re.mul a,t.im.mul a⟩

theorem V.component (t : V E u) (d : ℕ) :
    V E (fun x ↦ Center.component (u x) d) := by
  by_cases h : d = 1
  · simpa only [Center.component,h,ite_true] using t
  · simpa only [Center.component,h,ite_false] using t.mul t

theorem V.shrink (t : V E u) (d : Z E f) :
    V E (fun x ↦ ZTransform.shrink (f x) (u x)) := ⟨t.re.round d,t.im.round d⟩

theorem V.divideRound {v : α → VecZ} (a : V E u) (b : V E v) (i : Num E n) (t : Num E m) :
    V E (fun x ↦ Center.divideRound (u x) (v x) (n x) (m x)) := by
  have g := F.ratioZ a b
  exact (g.vec.scaled i.val).shrink (((Z.const 4).mul t.val).mul g.den)

theorem Grid.off (h : Grid E N s) (a : Z E f) (b : Z E g) :
    Z E (fun x ↦ Interp.off (N x) (f x) (g x)) := by
  have t := (a.mul (Z.const 128)).mul h.radius.val
  exact t.sub ((t.round b).mul b)

theorem canonicalLevel (z : Fraction) (h : 0 ≤ z.den) :
    levelIndex (Interp.canonical z) = levelIndex z := by
  by_cases hd : z.den = 0
  · simp [Interp.canonical,hd,levelIndex]
  · simp [Interp.canonical,hd,not_lt.mpr h]

theorem Grid.normalized (h : Grid E N s) (t : F E z)
    (level : Z E (fun x ↦ 2^levelIndex (z x))) :
    F E (fun x ↦ Interp.normalized (N x) (z x)) := by
  have d := t.den.mul level
  exact ⟨h.off t.re d,h.off t.im d,d⟩

theorem Grid.normal (h : Grid E N s) (t : F E z)
    (hz : ∀ x, 0 ≤ (z x).den) (level : Z E (fun x ↦ 2^levelIndex (z x))) :
    F E (fun x ↦ Interp.normalized (N x) (Interp.canonical (z x))) :=
  h.normalized t.canonical (level.eq (fun x ↦ by rw [canonicalLevel (z x) (hz x)]))

theorem oppositeHeight (level : Z E (fun x ↦ 2^levelIndex (z x))) :
    Z E (fun x ↦ 2^levelIndex (opposite (z x))) :=
  level.eq (fun x ↦ by rw [Peak.oppositeLevel])

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
