import FastLedgerMirror

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Mirror
open Frame.Copy
variable {xs : α → List ℤ}

variable (h : Job X n xs)
include h
theorem Job.test : X.CanTest (fun x ↦ (xs x).length) (Frame.Copy.state X n xs) := by
  let V := X.guards (fun x ↦ (xs x).length) (Frame.Copy.state X n xs)
  have hv : Extends V.world (X.before n) Sigma.fst :=
    Frame.Copy.earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ Frame.Copy.keep X xs lt)
  have hd := hv.number h.size
  apply World.Codec.testLt _ hd
  apply readAt (hv.number h.loc.start) hd (fun y ↦ Nat.le_of_lt_succ y.2.isLt)
  · intro y hy
    exact h.addr y.1 ⟨hy.large,hy.room⟩
  · intro y _
    exact Frame.Copy.cursor ..

theorem Job.partStep :
    (cur X n xs).Builds ((cur X n xs).putAt (Frame.Copy.target n xs) (Frame.Copy.value xs)) (fun _ ↦ 1) := by
  have hv : Extends (cur X n xs).world (X.before n) Sigma.fst :=
    Frame.Copy.earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ lt ↦ Frame.Copy.keep X xs lt)
  have hn := hv.number h.loc.start
  have hi : Num (cur X n xs).world.env (fun y ↦ y.2.val) :=
    readAt hn (hv.number h.size) (fun y ↦ y.2.isLt.le)
      (fun y hy ↦ h.addr y.1 ⟨hy.large,hy.room⟩) (fun _ _ ↦ Frame.Copy.cursor ..)
  apply write _ ((hn.add (Num.const 1)).add hi)
  · exact h.get
  · intro y hy
    have hs : X.Sound y.1 := ⟨hy.large,hy.room⟩
    have hl := h.loc.low _ hs
    have ht := h.loc.high _ hs
    have lt : y.2.val < (xs y.1).length := y.2.isLt
    change base (X.N y.1) ≤ n y.1 + 1 + y.2.val ∧ n y.1 + 1 + y.2.val < X.space y.1
    omega

theorem Job.shift : (halfway X n xs).Builds
    (nextImage (fun x ↦ (xs x).length) (Frame.Copy.state X n xs)) (fun _ ↦ 1) := by
  have hv : Extends (halfway X n xs).world (X.before n) Sigma.fst := by
    refine Frame.Copy.earlier h.addr (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    intro y i lt
    change i < n y.1 at lt
    change Function.update (Frame.Copy.state X n xs y.1 y.2.val)
      (n y.1 + 1 + y.2.val) (Frame.Copy.value xs y) i = X.data y.1 i
    rw [Function.update_of_ne (by omega)]
    exact Frame.Copy.keep X xs lt
  have hn := hv.number h.loc.start
  have ha : (halfway X n xs).Address (fun y ↦ n y.1) :=
    fun y hy ↦ h.addr y.1 ⟨hy.large,hy.room⟩
  have hi : Num (halfway X n xs).world.env (fun y ↦ y.2.val) := by
    apply readAt hn (hv.number h.size) (fun y ↦ y.2.isLt.le) ha
    intro y _
    change Function.update (Frame.Copy.state X n xs y.1 y.2.val)
      (n y.1 + 1 + y.2.val) (Frame.Copy.value xs y) (n y.1) = _
    rw [Function.update_of_ne (by omega),Frame.Copy.cursor]
  apply (write ha hn (hi.add (Num.const 1)).val).eq
  intro y _ i _ _
  exact congrFun (Frame.Copy.next X (xs := xs) (x := y.1) n y.2.isLt).symm i

theorem Job.run : X.Builds (fun x ↦ Frame.Copy.state X n xs x (xs x).length)
    (fun x ↦ 1+((1+1)*(xs x).length+1)) := by
  apply (write h.addr (h.loc.full.number h.loc.start) (Z.const 0)).seq
  apply loopFixed (S := Frame.Copy.state X n xs) (d := fun x ↦ (xs x).length) (t := fun _ ↦ 1)
  · intro x
    simp only [Frame.Copy.state,List.take_zero,Image.fill,Nat.cast_zero,change,putAt]
  · exact h.test
  · exact h.partStep.next h.shift

theorem Job.save :
    X.Saves n (fun x ↦ ((xs x).length:ℤ) :: xs x) (fun x ↦ 2*(xs x).length+2) := by
  apply Frame.Builds.eq (h.run.bound (r:=fun x ↦ 2*(xs x).length+2) (fun x _ => by omega))
  intro x _ i _ _
  have he := Frame.Copy.finish X n xs x ((xs x).length:ℤ)
  rw [← Frame.Copy.cursor X n xs x (xs x).length,Function.update_eq_self,Frame.Copy.cursor] at he
  exact congrFun he i

end Mirror
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
