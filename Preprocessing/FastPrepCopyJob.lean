import FastPrepCopyState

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

namespace Copy
variable {d : α → ℕ}

structure Job (X : Frame α) (n : α → ℕ) (f : α → ℤ) (xs : α → List ℤ) : Prop where
  loc : Located X n (fun x ↦ (xs x).length + 1)
  size : Num (X.before n).env (fun x ↦ (xs x).length)
  get : ∀ {β : Type} {U : World β} {q : β → α}, Extends U (X.before n) q →
    ∃ k, U.Span k (fun y ↦ f (q y) :: xs (q y))

variable (h : Job X n f xs)
include h

theorem Job.addr : X.Address n := h.loc.address (by intro; exact Nat.succ_pos _)

theorem Job.test : X.CanTest (fun x ↦ (xs x).length) (state X n xs) := by
  let V := X.guards (fun x ↦ (xs x).length) (state X n xs)
  have hv : Extends V.world (X.before n) Sigma.fst :=
    earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ keep X xs lt)
  have hd := hv.number h.size
  apply World.Codec.testLt _ hd
  apply readAt (hv.number h.loc.start) hd (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
  · intro y hy
    exact h.addr y.1 ⟨hy.large,hy.room⟩
  · intro y _
    exact cursor ..

def cur (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) :=
  X.stage (fun x ↦ (xs x).length) (state X n xs)

abbrev RunIdx (xs : α → List ℤ) := Step (fun x ↦ (xs x).length)

def target (n : α → ℕ) (xs : α → List ℤ) (y : RunIdx xs) := n y.1+1+y.2.val

def value (xs : α → List ℤ) (y : RunIdx xs) := (xs y.1)[y.2.val]'(y.2.isLt)

def halfway (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) :=
  (cur X n xs).change ((cur X n xs).putAt (target n xs) (value xs))

theorem Job.partStep :
    (cur X n xs).Builds ((cur X n xs).putAt (target n xs) (value xs)) (fun _ ↦ 1) := by
  have hv : Extends (cur X n xs).world (X.before n) Sigma.fst :=
    earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ keep X xs lt)
  have hn := hv.number h.loc.start
  have hi : Num (cur X n xs).world.env (fun y ↦ y.2.val) :=
    readAt hn (hv.number h.size) (fun y ↦ y.2.isLt.le)
      (fun y hy ↦ h.addr y.1 ⟨hy.large,hy.room⟩) (fun _ _ ↦ cursor ..)
  apply write _ ((hn.add (Num.const 1)).add hi)
  · obtain ⟨_,u⟩ := h.get hv
    apply u.read (hi.add (Num.const 1))
    intro y
    exact List.getElem?_eq_getElem (by simp)
  · intro y hy
    have hs : X.Sound y.1 := ⟨hy.large,hy.room⟩
    have hl := h.loc.low _ hs
    have ht := h.loc.high _ hs
    have lt : y.2.val < (xs y.1).length := y.2.isLt
    change base (X.N y.1) ≤ n y.1 + 1 + y.2.val ∧ n y.1 + 1 + y.2.val < X.space y.1
    omega

end Copy
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
