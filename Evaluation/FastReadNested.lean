import FastReadView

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
variable {γ : Type} {d : Codec γ} {v : α → Array γ}

theorem finite (d : Codec γ) (rep : ℕ → γ) (b : ℕ) (h : Num W.env p)
    (hi : ∀ x, p x < b) : d.view W (fun x ↦ rep (p x)) := by
  induction b generalizing α with
  | zero =>
    exact d.eq (d.const W (rep 0)) (fun x ↦ (Nat.not_lt_zero _ (hi x)).elim)
  | succ b ih =>
    apply d.casesOnFlag (b:=fun x ↦ p x < b) (testLt h (Num.const b))
    · exact ih (pullNum h (fun x : {x // p x < b} ↦ x.val)) (fun x ↦ x.property)
    · apply d.eq (d.const _ (rep b))
      intro y
      have hh := hi y.val
      have hk := y.property
      exact congrArg rep (show b = p y.val by omega)

theorem ArrayView.const (d : Codec γ) (deflt : γ) (W : World α) (v : Array γ) :
    d.ArrayView W (fun _ ↦ v) := by
  refine ⟨Num.const _,?_⟩
  intro β q p hp hi
  apply d.eq (d.finite (fun i ↦ v.getD i deflt) v.size hp hi)
  intro y
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (hi y),Option.getD_some]

def array (d : Codec γ) (deflt : γ) : Codec (Array γ) where
  pack := d.arrayWords
  view := d.ArrayView
  const := ArrayView.const d deflt
  pull := ArrayView.pull
  casesOnFlag := ArrayView.split
  load := ArrayView.load

theorem nested {e : γ} {u : α → Array (Array γ)}
    (h : (d.array e).ArrayView W u) (hn : Num W.env n) (hp : Num W.env p) (a : γ) :
    d.view W (fun x ↦ ((u x).getD (n x) #[]).getD (p x) a) := by
  have t : d.ArrayView W (fun x ↦ (u x).getD (n x) #[]) := h.getD hn #[]
  exact t.getD hp a

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
