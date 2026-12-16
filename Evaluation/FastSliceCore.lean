import FastFieldCore

namespace Rectangles.Analysis
namespace Line.Fixed
abbrev Column := Array VecZ
abbrev Pair := Column × Column

structure Leaf where
  tips : Array Tips
  cells : Array (Array Pair)

def fetchPair (T : Leaf) (d j : ℕ) := (T.cells.getD d #[]).getD j (#[],#[])

end Line.Fixed

namespace Digits.Fast.Level
open Line Line.Fixed
open Series (Counted)
variable {d j : ℕ}

-- Trace only reads of the prepared input. The output is produced in order.

theorem tabulateSize {α : Type} (f : ℕ → Counted α) (n : ℕ) :
    (tabulate f n).data.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tabulate,Array.size_push,ih]

theorem tabulateEq {α : Type} (f : ℕ → Counted α) {i n : ℕ} (a : α) (hi : i < n) :
    (tabulate f n).data.getD i a = (f i).data := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tabulate]
    by_cases h : i = n
    · subst i
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,tabulateSize,ite_true]
      rfl
    · simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_push,tabulateSize,h,ite_false] using
        ih (by omega)


def pairAt (T : Leaf) (n d j : ℕ) : Counted Columns :=
  let v := two ⟨T.cells,0⟩ d j (#[],#[])
  let x := Series.get ⟨v.data.1,0⟩ n 0
  let y := Series.get ⟨v.data.2,0⟩ n 0
  ⟨(x.data,y.data),v.reads+x.reads+y.reads⟩

def takeRow (T : Leaf) (n d : ℕ) := tabulate (pairAt T n d) (d+1)

def slice (T : Leaf) (n t : ℕ) : Counted Slice :=
  let u := Series.get ⟨T.tips,0⟩ n Tips.empty
  let v := tabulate (takeRow T n) t
  ⟨⟨u.data,v.data⟩,u.reads+v.reads⟩

theorem itemEq (T : Leaf) (n : ℕ) {t : ℕ} (hd : d < t) (hj : j < d+1) :
    let a := fetchPair T d j
    item (slice T n t).data d j = (a.1.getD n 0,a.2.getD n 0) := by
  simp only [item,slice,tabulateEq _ _ hd,takeRow,tabulateEq _ _ hj]
  rfl

end Digits.Fast.Level
end Rectangles.Analysis
