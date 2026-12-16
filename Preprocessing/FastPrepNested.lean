import FastPrepRagged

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
variable {e : Codec γ} {B : α → Array (Array γ)} {deflt : γ}
variable {q : β → Item B} {idx : β → ℕ}

namespace Plan

theorem inner (h : X.Plan n (e.array deflt) B) (ho : X.Links n (e.array deflt) B)
    (hc : Num ((X.newLink n (e.array deflt) B).before (position n (e.array deflt) B)).env
      (countOf (item B))) :
    (X.newLink n (e.array deflt) B).Plan (position n (e.array deflt) B) e (item B) :=
  ⟨h.locatedItem ho,hc⟩

theorem rowTime (j k t : ℕ) : (j+3)*t+1+3 ≤ (j+4)*(t+t*k+1) := by
  rw [Nat.mul_succ,Nat.mul_add]
  have := Nat.mul_le_mul_right t (show j+3 ≤ j+4 by omega)
  omega

theorem rowCost (e : Codec γ) (deflt : γ) (hw : FixedWidth e k)
    (j : ℕ) (A : Array (Array γ)) (hi : i < A.size) :
    (j+3)*(A.getD i #[]).size+1+3 + (j+4)*(e.array deflt).offset A i ≤
      (j+4)*(e.array deflt).offset A (i+1) := by
  rw [Image.offsetNext _ hi,Nat.mul_add,Nat.add_comm]
  change _ ≤ _ + (j+4)*(e.arrayWords A[i]).length
  rw [hw.length,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some]
  exact Nat.add_le_add_left (rowTime _ _ _) _

theorem rowsTime (h : X.Plan n (e.array deflt) B) (ho : X.Links n (e.array deflt) B)
    (hw : FixedWidth e k)
    (step : (X.newLink n (e.array deflt) B).Saves (position n (e.array deflt) B)
      (fun y ↦ e.arrayWords (item B y)) (fun y ↦ (j+3)*(item B y).size+1)) :
    X.Saves n (fun x ↦ (e.array deflt).arrayWords (B x))
      (fun x ↦ (j+4)*((e.array deflt).contents (B x)).length+1) := by
  let ht := fun (x : α) (i : ℕ) ↦ (j+3)*((B x).getD i #[]).size+1
  let uses := fun x i ↦ (j+4)*(e.array deflt).offset (B x) i
  have hu : ∀ x, X.Sound x → ∀ i < (B x).size, ht x i+3+uses x i ≤ uses x (i+1) :=
    fun x _ _ hi ↦ rowCost e deflt hw j (B x) hi
  have he : prices (countOf B) ht = (fun y ↦ (j+3)*(item B y).size+1) := by
    funext y
    have hi : y.2.val < (B y.1).size := y.2.isLt
    simp only [prices,ht,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,
      Option.getD_some,item]
    rfl
  apply Builds.bound (h.array ho (he.symm ▸ step) hu)
  intro x _
  rw [show uses x (B x).size = (j+4)*((e.array deflt).contents (B x)).length by
    rw [← Image.offsetEnd]]

end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
