import FastReadPlacement
import FastCalcBounds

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
open Calc
variable {N s l r e d : α → ℕ} {u : α → VecZ}

def Test (W : World α) (b : α → Prop) [∀ x, Decidable (b x)] :=
  Z W.env (fun x ↦ if b x then 1 else 0)

theorem neg {b : α → Prop} [∀ x, Decidable (b x)] (t : Test W b) :
    Test W (fun x ↦ ¬b x) := by
  refine ((Z.const 1).sub t).eq ?_
  intro x
  by_cases hb : b x <;> simp [hb]

theorem same (a : Num W.env n) (b : Num W.env p) : Test W (fun x ↦ n x = p x) :=
  (a.val.equal b.val).eq (by simp)

theorem le (a : Num W.env n) (b : Num W.env p) : Test W (fun x ↦ n x ≤ p x) := by
  have t := neg (b:=fun x ↦ p x < n x) (Codec.testLt b a)
  unfold Test at *
  simpa only [not_lt] using t

theorem flag {b : α → Prop} [∀ x, Decidable (b x)] (t : Test W b) :
    Flag W.env (fun x ↦ decide (b x)) := by
  unfold Test at t
  exact t.eq (by simp)

theorem floor (t : Num W.env d) (i : Num W.env e) :
    Num W.env (fun x ↦ Level.floorBlock (d x) (e x)) :=
  ((i.sub (Num.const 1)).div t).mul t

theorem localSize (g : Grid W.env N s) (t : Num W.env d) :
    Num W.env (fun x ↦ Transfer.localSize (N x) (d x)) :=
  ((Num.const 512).mul (g.radius.pow 2)).max t

theorem cell (g : Grid W.env N s) (t : Num W.env d) :
    Num W.env (fun x ↦ Transfer.cell (N x) (s x) (Transfer.localSize (N x) (d x))) :=
  (g.sample.mul (((Num.const 16).mul g.root).mul (localSize g t))).div g.grid

theorem ends (a : Num W.env l) (b : Num W.env r) :
    Test W (fun x ↦ l x ≤ r x) ∧ Num W.env (fun x ↦ l x-1) ∧ Num W.env r :=
  ⟨le a b,a.sub (Num.const 1),b⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
