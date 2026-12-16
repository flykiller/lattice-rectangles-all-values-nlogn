import FastReadPacket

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
variable {N s e : α → ℕ} {u : α → RowTables} {b : α → Center.Kernel}
variable {r : α → Row} {T : α → Single.Bank} {z : α → Level.Job} {v : α → Bundle}

theorem execute (g : Grid W.env N s) (j : JobView W z)
    (t : Codec.rowTables.view W u) (hb : Prepared N (fun x ↦ (u x).kernel))
    (y : Codec.points.view W T) (p : Bool) (h : Fin k → Fin Nodal.orders) :
    JobData W.env h N s T (fun x ↦ (Level.execute (N x) (s x) k p (u x) (z x)).data) := by
  obtain ⟨live,line,i,r,he,ha,hl,hi,hr⟩ := j
  have ht := row g hr t hb p h
  refine ⟨live,line,i,r,fun x ↦ (getRow (N x) (s x) (denominator (N x)) (r x) p k (u x)).data,
    ?_,ha,hl,hi,Codec.point y g hi,hr,ht⟩
  intro x
  simp only [he x]
  cases live x <;> cases line x <;> rfl

def serveRows (N s k e : ℕ) (p : Bool) (u : RowTables) (v : Bundle) : RowsOut :=
  let f := Level.execute N s k p u
  ⟨(f (partJob N s (width N 4) v.high)).data,(f (partJob N s (width N 3) v.mid)).data,
    (f (partJob N s (width N 2) v.low)).data,(f (leafJob N s e v.tail)).data⟩

theorem serveSome (N s k e : ℕ) (p : Bool) (u : RowTables) (v : Bundle) :
    (Level.serve N s k e p u (some v)).data = some (v,serveRows N s k e p u v) := rfl

theorem serve (g : Grid W.env N s) (j : Jobs W N s e v)
    (t : Codec.rowTables.view W u) (hb : Prepared N (fun x ↦ (u x).kernel))
    (y : Codec.points.view W T) (p : Bool) (h : Fin k → Fin Nodal.orders) :
    let a := fun x ↦ serveRows (N x) (s x) k (e x) p (u x) (v x)
    JobData W.env h N s T (fun x ↦ (a x).high) ∧ JobData W.env h N s T (fun x ↦ (a x).mid) ∧
    JobData W.env h N s T (fun x ↦ (a x).low) ∧ JobData W.env h N s T (fun x ↦ (a x).tail) :=
  ⟨execute g j.high t hb y p h,execute g j.mid t hb y p h,
    execute g j.low t hb y p h,execute g j.last t hb y p h⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
