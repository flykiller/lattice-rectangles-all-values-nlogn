import FastReadFar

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
open Calc Level Transfer
variable {N s d e : α → ℕ} {u : α → Pile} {T : α → BankZ} {A : α → Level.Index}

theorem oneTerm (g : Grid W.env N s) (h : Codec.pile.view W u) (i : ℕ) :
    V W.env (fun x ↦ contribution (N x) (s x) (u x) i) := by
  let z := fun x ↦ (u x).toArray.getD i (0,#[])
  have t : (Codec.unsigned.pair Codec.vecList).view W z :=
    Codec.atIndex (d:=Codec.unsigned.pair Codec.vecList) (e:=(0,#[]))
      (v:=fun x ↦ (u x).toArray) h (Num.const i) (0,#[])
  exact numerator (d:=fun x ↦ (z x).1) (u:=fun x ↦ (z x).2) g t.1 t.2

theorem partialView (g : Grid W.env N s) (h : Codec.pile.view W u) (i k : ℕ) :
    V W.env (fun x ↦ partialSum (N x) (s x) (u x) i k) := by
  induction k generalizing i with
  | zero => exact V.const 0
  | succ k ih =>
    have t : (Codec.unsigned.pair Codec.vecList).ArrayView W (fun x ↦ (u x).toArray) := h
    have hl := t.size.eq (m:=fun x ↦ (u x).length) (fun _ ↦ List.size_toArray)
    exact V.select (Codec.testLt (Num.const i) hl) ((oneTerm g h i).add (ih (i+1))) (V.const 0)

theorem farView (g : Grid W.env N s) (h : Codec.pile.view W u)
    (hu : ∀ x, (u x).length ≤ 3) :
    V W.env (fun x ↦ (Level.combine (N x) (s x) (u x)).data) := by
  apply (partialView g h 0 3).eq
  intro x
  exact partialEq _ _ _ (i:=0) (k:=3) (hu x)

def selectedPile (N s d e : ℕ) (T : BankZ) :=
  (T.getD (e/d) #[]).getD (Transfer.cell N s (Transfer.localSize N d)) []

theorem readPile (g : Grid W.env N s) (t : Codec.bank.view W T)
    (hd : Num W.env d) (he : Num W.env e) :
    Codec.pile.view W (fun x ↦ selectedPile (N x) (s x) (d x) (e x) (T x)) :=
  Codec.two (d:=Codec.pile) (a:=[]) (T:=T) t (he.div hd) (cell g hd) []

theorem planView (g : Grid W.env N s) (t : Codec.indexes.view W A)
    (hd : Num W.env d) (he : Num W.env e) :
    Codec.plan.view W (fun x ↦ atCell (N x) (s x) (d x) (e x) (A x)) :=
  Codec.two (d:=Codec.plan) (a:=.flat .empty) (T:=A) t
    ((he.div hd).sub (Num.const 1)) (cell g hd) (.flat .empty)

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
