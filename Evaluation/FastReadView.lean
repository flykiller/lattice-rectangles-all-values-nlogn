import FastReadArray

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

structure ArrayView (d : Codec γ) (W : World α) (v : α → Array γ) : Prop where
  size : Num W.env (fun x ↦ (v x).size)
  access : ∀ {β : Type} (q : β → α) {p : β → ℕ}, Num (W.pull q).env p →
    ∀ hi : ∀ y, p y < (v (q y)).size, d.view (W.pull q) (fun y ↦ (v (q y))[p y]'(hi y))

theorem ArrayView.get (h : d.ArrayView W v) (hp : Num W.env p)
    (hi : ∀ x, p x < (v x).size) :
    d.view W (fun x ↦ (v x)[p x]'(hi x)) := h.access id hp hi

theorem testLt (h : Num W.env n) (k : Num W.env p) :
    Z W.env (fun x ↦ if n x < p x then 1 else 0) :=
  (h.val.lt k.val).eq (by simp)

theorem ArrayView.getD (h : d.ArrayView W v) (hp : Num W.env p) (deflt : γ) :
    d.view W (fun x ↦ (v x).getD (p x) deflt) := by
  apply d.casesOnFlag (b:=fun x ↦ p x < (v x).size) (testLt hp h.size)
  · let q : {x // p x < (v x).size} → α := Subtype.val
    apply d.eq (h.access q (pullNum hp q) (fun y ↦ y.property))
    intro y
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem y.property,Option.getD_some]
  · apply d.eq (d.const _ deflt)
    intro y
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_gt y.property),
      Option.getD_none]

theorem ArrayView.pull (h : d.ArrayView W v) (q : β → α) :
    d.ArrayView (W.pull q) (fun y ↦ v (q y)) :=
  ⟨pullNum h.size q,fun {_} r {_} hp hi ↦ h.access (fun z ↦ q (r z)) hp hi⟩

theorem ArrayView.split {b : α → Prop} [∀ x, Decidable (b x)]
    (h : Z W.env (fun x ↦ if b x then 1 else 0))
    (l : d.ArrayView (W.restrict b) (fun x ↦ v x.val))
    (r : d.ArrayView (W.restrict (fun x ↦ ¬b x)) (fun x ↦ v x.val)) :
    d.ArrayView W v := by
  refine ⟨branchNum h l.size r.size,?_⟩
  intro β q p hp hi
  apply d.casesOnFlag (b:=fun y ↦ b (q y)) (pullZ h q)
  · let u : {y // b (q y)} → Subtype b := fun y ↦ ⟨q y.val,y.property⟩
    exact l.access u (pullNum hp (fun y : {y // b (q y)} ↦ y.val)) (fun y ↦ hi y.val)
  · let u : {y // ¬b (q y)} → {x // ¬b x} := fun y ↦ ⟨q y.val,y.property⟩
    exact r.access u (pullNum hp (fun y : {y // ¬b (q y)} ↦ y.val)) (fun y ↦ hi y.val)

theorem ArrayView.load (h : W.Span n (fun x ↦ d.arrayWords (v x))) : d.ArrayView W v :=
  ⟨arraySize h,fun {_} q {_} hp hi ↦ arrayGet (h.pull q) hp hi⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
