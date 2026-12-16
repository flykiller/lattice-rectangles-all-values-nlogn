import FastPrepOnePlace

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

variable {d : α → ℕ} {a' : α → ℕ → ℤ}

theorem Writer.mapOne (h : Writer W (fun x ↦ [f x]) t) (hf : W.Narrow f)
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Z U.env (fun y ↦ f (q y)) → Z U.env (fun y ↦ g (q y))) :
    Writer W (fun x ↦ [g x]) (fun x ↦ t x+1) := by
  refine ⟨Num.const 1,?_⟩
  intro β Y q p v l
  let a := fun y ↦ f (q y)
  have he := l.replaced a
  have h' := step (he.full.trans ((beforeOne Y p a).trans v)) (l.one (v.narrow hf))
  exact saveAgain (h.put v l)
    (scalar (he.address (fun _ ↦ Nat.succ_pos 0)) (he.full.number he.start) h') (fun _ ↦ Nat.succ_pos 0)

theorem Emits.slowCases {b : α → Prop} [∀ x, Decidable (b x)]
    (hb : Z (SeriesWork.env W) (fun x ↦ if b x then 1 else 0))
    (hpos : ∀ x, 0 < (xs x).length)
    (yes : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, b (q y)) → Emits U (fun y ↦ xs (q y)) (fun y ↦ t (q y)))
    (no : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      (∀ y, ¬b (q y)) → Emits U (fun y ↦ xs (q y)) (fun y ↦ t (q y))) :
    Emits W xs (fun x ↦ precision (W.N x)+(t x+1)) := by
  constructor
  intro β Y q p v l bd
  let a := fun y ↦ if b (q y) then (1:ℤ) else 0
  have hl : Y.Located p (fun _ ↦ 1) :=
    ⟨l.low,fun y hy ↦ (Nat.add_le_add_left (hpos _) _).trans (l.high y hy),l.start⟩
  have hu := hl.one (f := a) (v.narrow (SeriesWork.realize hb).narrow)
  have hv := (beforeOne Y p a).trans v
  have he := l.replaced a
  refine saveAgain ((Values.single hb).writer.put v hl) ?_ (fun y ↦ hpos (q y))
  apply branch (b := fun y ↦ b (q y)) (t := fun y ↦ t (q y)) hu
  · have u := restrictBefore (C := fun y ↦ b (q y)) (Y.replaceOne p a) p
    exact (yes (u.trans hv) (fun y ↦ y.property)).save (he.pull _) (bd.move u.size)
  · have u := restrictBefore (C := fun y ↦ ¬b (q y)) (Y.replaceOne p a) p
    exact (no (u.trans hv) (fun y ↦ y.property)).save (he.pull _) (bd.move u.size)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
