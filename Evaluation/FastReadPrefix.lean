import FastReadServe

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
open Calc Level

def transform (N s k q e : ℕ) (u : Option Pieces) : Option Bundle :=
  (emit q k (narrow N e k (Level.finish N s u).data).data).data

theorem prefixEq (N s k q e : ℕ) (u : PreparedZ) :
    transform N s k q e (readPrefix N s u e).data =
      if e = 0 then none else some (bundle N s k q e u) := by
  by_cases h : e = 0
  · rw [readPrefix,ite_eq_left h,ite_eq_left h]
    rfl
  · rw [readPrefix,ite_eq_right h,ite_eq_right h]
    rfl

def accepted (l r e : ℕ) : Bool := decide (l ≤ r ∧ e ≠ 0)

def side (N s k q l r e : ℕ) (u : PreparedZ) :=
  if accepted l r e then some (bundle N s k q e u) else none

theorem sideEq (N s k q l r e : ℕ) (u : PreparedZ) (h : l ≤ r) :
    transform N s k q e (readPrefix N s u e).data = side N s k q l r e u := by
  rw [prefixEq]
  by_cases he : e = 0 <;> simp [side,accepted,h,he]

theorem intervalEq (N s k q l r : ℕ) (u : PreparedZ) :
    (readInterval N s q k u l r).data = (side N s k q l r r u,side N s k q l r (l-1) u) := by
  change (transform N s k q r (Level.query N s u l r).data.1,
    transform N s k q (l-1) (Level.query N s u l r).data.2) = _
  rw [Level.query]
  by_cases h : l ≤ r
  · rw [ite_eq_left h]
    exact congrArg₂ Prod.mk (sideEq _ _ _ _ _ _ _ _ h) (sideEq _ _ _ _ _ _ _ _ h)
  · rw [ite_eq_right h]
    simp only [side,accepted,h,false_and,decide_false,Bool.false_eq_true,↓reduceIte]
    rfl

def endpoint (N s k q l r e : ℕ) (p : Bool) (u : PreparedZ) (v : RowTables) : Interp.Input :=
  let a := bundle N s k q e u
  if accepted l r e then some (a,serveRows N s k e p v a) else none

theorem endEq (N s k q l r e : ℕ) (p : Bool) (u : PreparedZ) (v : RowTables) :
    (Level.serve N s k e p v (side N s k q l r e u)).data =
      endpoint N s k q l r e p u v := by
  unfold endpoint side
  cases accepted l r e <;> rfl

theorem sampleEq (N s k q l r : ℕ) (p : Bool) (u : PreparedZ) (v : RowTables) :
    (sampleInterval N s q k p u v l r).data =
      (endpoint N s k q l r r p u v,endpoint N s k q l r (l-1) p u v) := by
  simp only [sampleInterval,intervalEq,endEq]

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
