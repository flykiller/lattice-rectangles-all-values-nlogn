import FastReadRows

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

namespace Codec
open Calc
variable {γ : Type} {d : Codec γ} {e : γ} {v : α → Array γ}

theorem atIndex (h : (d.array e).view W v) (i : Num W.env n) (a : γ) :
    d.view W (fun x ↦ (v x).getD (n x) a) := ArrayView.getD h i a

theorem powers {T : α → Level.Powers} (h : pillars.view W T) (j : Num W.env n) (k : ℕ) :
    Powers W.env k (fun x ↦ (Level.takePowers (T x) (n x) k).data) := by
  intro i hi
  have t := atIndex (atIndex (d:=unsigned.array 0) h (Num.const i) #[]) (j.add (Num.const 1)) 0
  apply Num.eq (show Num W.env
    (fun x ↦ ((T x).getD i #[]).getD (n x+1) 0) from t)
  intro x
  simp only [Level.takePowers,Level.tabulateEq _ _ (by omega : i < k+1)]
  rfl

structure Index (W : World α) (a : α → Series.Address) : Prop where
  level : Num W.env (fun x ↦ (a x).level)
  col : Num W.env (fun x ↦ (a x).col)
  row : Num W.env (fun x ↦ (a x).row)
  count : Num W.env (fun x ↦ (a x).count)

variable {a : α → Series.Address} {h : Fin k → Fin Nodal.orders}

theorem fetch {T : α → Series.Store} (t : stack.view W T) (q : Index W a) :
    Calc.Column W.env h (fun x ↦ (Series.query (T x) (a x)).data) := by
  unfold stack at t
  have v := atIndex (atIndex (atIndex (atIndex t q.level #[]) q.col #[]) q.row #[]) q.count 0
  exact fun i ↦ v (h i)

theorem columns {T : α → Series.Tables} (t : series.view W T) (q : Index W a) :
    TwoColumns W.env h (fun x ↦ (Series.pair (T x) (a x)).data) :=
  ⟨fetch (T:=fun x ↦ (T x).plain) t.1 q,fetch (T:=fun x ↦ (T x).weighted) t.2 q⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
