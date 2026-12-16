import FastPrepVariableOutput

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

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Located

theorem overHeader (X : Frame α) (n : α → ℕ) :
    Extends (X.before (fun x ↦ n x+1)) (X.before n) id :=
  advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Nat.le_succ _) (fun _ _ _ _ ↦ rfl)

theorem left (l : X.Located n (fun x ↦ (World.join (xs x) (ys x)).length)) :
    X.Located (fun x ↦ n x+1) (fun x ↦ (xs x).length) := by
  refine ⟨fun x h ↦ (l.low x h).trans (Nat.le_succ _),?_, (overHeader X n).number
    (l.start.add (Num.const 1))⟩
  intro x hx
  have ht := l.high x hx
  simp only [World.join,List.length_cons,List.length_append] at ht
  omega

theorem right (l : X.Located n (fun x ↦ (World.join (xs x) (ys x)).length))
    (hl : Num (X.written (fun x ↦ n x+1) xs).env (fun x ↦ (xs x).length)) :
    (X.after (fun x ↦ n x+1) xs).Located (fun x ↦ n x+1+(xs x).length)
      (fun x ↦ (ys x).length) := by
  refine ⟨fun x h ↦ (l.left.low x ⟨h.large,h.room⟩).trans (Nat.le_add_right _ _),?_,
    ((X.writtenBefore _ xs).number l.left.start).add hl⟩
  intro x hx
  have ht := l.high x ⟨hx.large,hx.room⟩
  simp only [World.join,List.length_cons,List.length_append] at ht
  change _ ≤ X.space x
  omega

theorem finish (l : X.Located n (fun x ↦ (World.join (xs x) (ys x)).length))
    (hl : Num (X.written (fun x ↦ n x+1) xs).env (fun x ↦ (xs x).length)) :
    let Y := X.after (fun x ↦ n x+1) (fun x ↦ xs x ++ ys x)
    Y.Address n ∧ Num Y.world.env n ∧ Num Y.world.env (fun x ↦ (xs x).length) := by
  intro Y
  let z := fun x ↦ n x+1
  let a := fun x ↦ z x+(xs x).length
  have v : Extends Y.world (X.written z xs) id := by
    refine ⟨fun _ ↦ rfl,?_⟩
    intro w m M x hm
    obtain ⟨hs,rfl,ht⟩ := hm
    have hu : a x ≤ Y.space x := (l.right hl).top x ⟨hs.large,hs.room⟩
    refine ⟨⟨hs.large,hs.room⟩,rfl,hu,ht.input,?_⟩
    intro i hi hh
    have he := ht.data i hi (lt_of_lt_of_le hh hu)
    simp only [Y,after,change,filled,Image.append] at he
    change i < n x+1+(xs x).length at hh
    rw [Image.outside _ _ _ (Or.inl hh)] at he
    exact he
  have he := v.trans ((X.writtenBefore z xs).trans (overHeader X n))
  exact ⟨fun x hx ↦ l.address (fun _ ↦ Nat.succ_pos _) x ⟨hx.large,hx.room⟩,
    he.number l.start,v.number hl⟩

end Located
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
