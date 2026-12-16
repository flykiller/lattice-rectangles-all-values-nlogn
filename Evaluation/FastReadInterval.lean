import FastReadPrefix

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
variable {N s l r e : α → ℕ} {u : α → PreparedZ} {v : α → RowTables}
variable {T : α → Single.Bank}

theorem accept (a : Num W.env l) (b : Num W.env r) (i : Num W.env e) :
    Calc.Flag W.env (fun x ↦ accepted (l x) (r x) (e x)) := by
  have t : Z W.env (fun x ↦ if l x ≤ r x then 1 else 0) := le a b
  have z : Z W.env (fun x ↦ if e x ≠ 0 then 1 else 0) :=
    neg (same i (Num.const 0))
  apply flag (b:=fun x ↦ l x ≤ r x ∧ e x ≠ 0)
  refine (t.mul z).eq ?_
  intro x
  by_cases he : l x ≤ r x <;> by_cases hi : e x = 0 <;> simp [he,hi]

theorem endpointView (g : Codec.Sizes W N s) (t : Codec.LevelView W u)
    (hu : ∀ x, ShortLayers (u x).layers) (y : Codec.points.view W T)
    (j : Codec.rowTables.view W v) (hb : Prepared N (fun x ↦ (v x).kernel))
    (a : Num W.env l) (b : Num W.env r) (i : Num W.env e)
    (p : Bool) (h : Fin k → Fin Nodal.orders) (q : ℕ) :
    Calc.Endpoint W.env h q N s T (fun x ↦
      endpoint (N x) (s x) k q (l x) (r x) (e x) p (u x) (v x)) := by
  have z := bundleView g t hu i k q
  have ht := serve g.grid (jobs g i z) j hb y p h
  exact ⟨_,fun x ↦ bundle (N x) (s x) k q (e x) (u x),fun x ↦
    serveRows (N x) (s x) k (e x) p (v x) (bundle (N x) (s x) k q (e x) (u x)),
    fun _ ↦ rfl,accept a b i,z.high.part,z.mid.part,z.low.part,z.vals,ht⟩

theorem interval (g : Codec.Sizes W N s) (t : Codec.LevelView W u)
    (hu : ∀ x, ShortLayers (u x).layers) (y : Codec.points.view W T)
    (j : Codec.rowTables.view W v) (hb : Prepared N (fun x ↦ (v x).kernel))
    (a : Num W.env l) (b : Num W.env r) (p : Bool)
    (h : Fin k → Fin Nodal.orders) (q : ℕ) :
    let data := fun x ↦
      (sampleInterval (N x) (s x) q k p (u x) (v x) (l x) (r x)).data
    Calc.Endpoint W.env h q N s T (fun x ↦ (data x).1) ∧
    Calc.Endpoint W.env h q N s T (fun x ↦ (data x).2) := by
  simp only [sampleEq]
  exact ⟨endpointView g t hu y j hb a b b p h q,
    endpointView g t hu y j hb a b (a.sub (Num.const 1)) p h q⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
