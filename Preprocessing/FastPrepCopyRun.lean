import FastPrepCopyJob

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

variable (h : Job X n f xs)
include h

theorem Job.shift : (halfway X n xs).Builds
    (nextImage (fun x ↦ (xs x).length) (state X n xs)) (fun _ ↦ 1) := by
  have hv : Extends (halfway X n xs).world (X.before n) Sigma.fst := by
    refine earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    intro y i lt
    change i < n y.1 at lt
    change Function.update (state X n xs y.1 y.2.val)
      (n y.1 + 1 + y.2.val) (value xs y) i = X.data y.1 i
    rw [Function.update_of_ne (by omega)]
    exact keep X xs lt
  have hn := hv.number h.loc.start
  have ha : (halfway X n xs).Address (fun y ↦ n y.1) :=
    fun y hy ↦ h.addr y.1 ⟨hy.large,hy.room⟩
  have hi : Num (halfway X n xs).world.env (fun y ↦ y.2.val) := by
    apply readAt hn (hv.number h.size) (fun y ↦ y.2.isLt.le) ha
    intro y _
    change Function.update (state X n xs y.1 y.2.val)
      (n y.1 + 1 + y.2.val) (value xs y) (n y.1) = _
    rw [Function.update_of_ne (by omega),cursor]
  apply (write ha hn (hi.add (Num.const 1)).val).eq
  intro y _ i _ _
  exact congrFun (next X (xs := xs) (x := y.1) n y.2.isLt).symm i

theorem Job.run : X.Builds (fun x ↦ state X n xs x (xs x).length)
    (fun x ↦ 1+((1+1)*(xs x).length+1)) := by
  apply (write h.addr (h.loc.full.number h.loc.start) (Z.const 0)).seq
  apply loopFixed (S := state X n xs) (d := fun x ↦ (xs x).length) (t := fun _ ↦ 1)
  · intro x
    simp only [state,List.take_zero,Image.fill,Nat.cast_zero,change,putAt]
  · exact h.test
  · exact h.partStep.next h.shift

theorem Job.save :
    X.Saves n (fun x ↦ f x :: xs x) (fun x ↦ 3*((xs x).length+1)) := by
  let V := X.change (fun x ↦ state X n xs x (xs x).length)
  have hv : Extends V.world (X.before n) id :=
    earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ keep X xs lt)
  have ha : V.Address n := fun x hx ↦ h.addr x ⟨hx.large,hx.room⟩
  have hf : Z V.world.env f := by
    obtain ⟨_,u⟩ := h.get hv
    exact u.read (Num.const 0) (fun _ ↦ rfl)
  refine ((h.run.seq (write ha (hv.number h.loc.start) hf)).bound ?_).eq ?_
  · intro x _
    omega
  · intro x _ i _ _
    exact congrFun (finish X n xs x (f x)) i

end Copy
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
