import FastPrepCopyRun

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

variable {a' : α → γ}

theorem cons (h : Packed (X.before n) e a') (m : Measured e)
    (ht : ∀ x, e.pack (a' x) = f x :: xs x)
    (l : X.Located n (fun x ↦ (e.pack (a' x)).length)) : Job X n f xs := by
  refine ⟨?_,?_,?_⟩
  · have eq : (fun x ↦ (e.pack (a' x)).length) = fun x ↦ (xs x).length + 1 := by
      funext x
      rw [ht,List.length_cons]
    exact eq ▸ l
  · exact ((h.measure m).sub (Num.const 1)).eq (by intro x; simp [ht])
  · intro β U q v
    obtain ⟨k,g⟩ := h.extend v
    exact ⟨k,g.eq (fun y ↦ ht (q y))⟩

end Copy

theorem Packed.copy {a' : α → γ} (h : Packed W e a') (m : Measured e)
    (hp : ∀ x, 0 < (e.pack (a' x)).length) :
    Writer W (fun x ↦ e.pack (a' x)) (fun x ↦ 3 * (e.pack (a' x)).length) := by
  refine ⟨h.measure m,?_⟩
  intro β Y q p v l
  let src := fun y ↦ e.pack (a' (q y))
  have hs : ∀ y, src y ≠ [] := fun y ↦ List.ne_nil_of_length_pos (hp (q y))
  have ht : ∀ y, src y = (src y).head (hs y) :: (src y).tail :=
    fun y ↦ (List.cons_head_tail (hs y)).symm
  have b := (Copy.cons (h.extend v) m ht l).save
  change Y.Saves p src (fun y ↦ 3*(src y).length)
  have he : src = fun y ↦ (src y).head (hs y) :: (src y).tail := funext ht
  conv => arg 3; rw [he]
  have hr : (fun y ↦ 3*(src y).length) = fun y ↦ 3*((src y).tail.length+1) := by
    funext y
    rw [List.length_tail, Nat.sub_add_cancel (hp (q y))]
  rw [hr]
  exact b

end Frame

namespace SeriesWork.Tapes
variable {W : World α}
open Cells.Setup.Frame

theorem Present.copy {d : Codec ℕ} (h : Present W d) (hd : Bound d)
    (hp : ∀ N, 0 < (d.pack N).length) : Makes W d := by
  obtain ⟨k,g⟩ := hd.memory
  apply (Packed.copy h hd.measured (fun x ↦ hp (W.N x))).emit.rescale (3*k)
  intro x hn
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 3 ((g _ hn).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (precisionPos _))))

end SeriesWork.Tapes
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
