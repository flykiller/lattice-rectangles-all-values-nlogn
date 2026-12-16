import FastReadTasks
import FastReadLevel

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Route
open Calc Series
variable {N s : α → ℕ} {u : α → Fraction} {r : α → Row}

theorem larger (h : Z W.env f) (j : Z W.env g) :
    Z W.env (fun x ↦ max (f x) (g x)) := by
  refine (Z.select (h.lt j) j h).eq ?_
  intro x
  by_cases hh : f x < g x
  · simp [hh,max_eq_right hh.le]
  · simp [hh,max_eq_left (not_lt.mp hh)]

theorem logOne (i : ℕ) : Nat.log 2 (max i 1) = Nat.log 2 i := by
  cases i with
  | zero => decide
  | succ i => rw [max_eq_left (by omega : 1 ≤ i+1)]

theorem levels (h : Num W.env n) :
    Num W.env (fun x ↦ Nat.log 2 (n x)) ∧ Z W.env (fun x ↦ 2^Nat.log 2 (n x)) := by
  have t := h.max (Num.const 1)
  have he : ∀ x, 0 < max (n x) 1 := fun _ ↦ by omega
  exact ⟨(World.readLog t he).eq (fun x ↦ logOne (n x)),
    (World.readPower t he).val.eq (by simp [logOne])⟩

theorem level (z : F W.env u) :
    Num W.env (fun x ↦ levelIndex (u x)) ∧ Z W.env (fun x ↦ 2^levelIndex (u x)) :=
  levels (((larger z.den (larger z.re.abs z.im.abs)).div z.den).toNat)

theorem cellIndex (a : Grid W.env N s) (h : Z W.env f) (d : Z W.env g)
    (e : Z W.env (fun x ↦ 2^n x)) :
    Num W.env (fun x ↦ Series.cellIndex (N x) (n x) (f x) (g x)) :=
  ((((h.mul (Z.const 128)).mul a.radius.val).round (d.mul e)).add
    ((Z.const 257).mul a.radius.val)).toNat

theorem locateIndex (a : Grid W.env N s) (z : F W.env u) (b : Num W.env n) :
    Codec.Index W (fun x ↦ Series.locate (N x) (u x) (n x)) := by
  obtain ⟨l,h⟩ := level z
  exact ⟨l,cellIndex a z.re z.den h,cellIndex a z.im z.den h,b⟩

theorem indices (a : Grid W.env N s) (t : LineData W.env r) :
    let j := fun x ↦ Calc.key (N x) (s x) (r x)
    Z W.env (fun x ↦ 2^levelIndex (j x).offset) ∧
    Codec.Index W (fun x ↦ (j x).left) ∧ Codec.Index W (fun x ↦ (j x).right) := by
  have u := a.ratio t
  have v := u.closest t.last
  have z := u.move v
  exact ⟨(level z).2,locateIndex a z.opposite v,locateIndex a z (t.last.sub v)⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
