import FastPrepBefore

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
variable {q : β → α} {Y' : Frame β} {p' : β → ℕ}

structure Located (X : Frame α) (n r : α → ℕ) : Prop where
  low : ∀ x, X.Sound x → base (X.N x) ≤ n x
  high : ∀ x, X.Sound x → n x + r x ≤ X.space x
  start : Num (X.before n).env n

theorem Located.top (h : X.Located n r) (x : α) (hx : X.Sound x) : n x ≤ X.space x :=
  (Nat.le_add_right _ _).trans (h.high x hx)

theorem Located.full (h : X.Located n r) : Extends X.world (X.before n) id := includeBefore h.top

theorem Located.address (h : X.Located n r) (hr : ∀ x, 0 < r x) : X.Address n := by
  intro x hx
  exact ⟨h.low x hx,(Nat.lt_add_of_pos_right (hr x)).trans_le (h.high x hx)⟩

theorem Located.single (h : X.Located n (fun _ ↦ 1)) (hf : Z (X.before n).env f) :
    X.Saves n (fun x ↦ [f x]) (fun _ ↦ 1) :=
  scalar (h.address (fun _ ↦ by decide)) (h.full.number h.start) (h.full.scalar hf)

theorem beforeField (hf : (X.before n).Narrow f)
    (hp : ∀ x, X.Sound x → base (X.N x) ≤ p x ∧ p x < n x)
    (he : ∀ x, X.Sound x → X.data x (p x) = f x) :
    (X.before n).Field p f := by
  refine ⟨hf,?_⟩
  intro x m w M hx
  obtain ⟨hs,rfl,hn,_,ht⟩ := hx
  obtain ⟨hl,hh⟩ := hp x hs
  exact ⟨hh.trans_le hn,by rw [ht _ hl hh,he _ hs]⟩

theorem beforeIndex (hp : Num (X.before n).env p) (hr : Num (X.before n).env r)
    (hd : ∀ x, t x ≤ r x) (hb : ∀ x, X.Sound x → base (X.N x) ≤ p x ∧ p x < n x)
    (he : ∀ x, X.Sound x → X.data x (p x) = (t x:ℤ)) : Num (X.before n).env t := by
  obtain ⟨D,d⟩ := (World.realize hr.val).narrow
  exact (beforeField ⟨D,fun x hx ↦ World.smallNatLe (d x hx) (hd x)⟩ hb he).num hp

theorem readAt (hp : Num X.world.env p) (hr : Num X.world.env r)
    (hd : ∀ x, t x ≤ r x) (hb : X.Address p)
    (he : ∀ x, X.Sound x → X.data x (p x) = (t x:ℤ)) : Num X.world.env t := by
  obtain ⟨D,d⟩ := (World.realize hr.val).narrow
  exact read hb hp ⟨D,fun x hx ↦ World.smallNatLe (d x hx) (hd x)⟩ he

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
