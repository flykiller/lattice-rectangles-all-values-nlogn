import FastPrepState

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {l D B : ℕ} {d : α → ℕ} {S : α → ℕ → Fin (l+1) → ℤ}
variable {u v : Fin (l+1) → ℤ} {fs : List (Formula (Fin (l+1)))}


def inspect (k : ℕ) : Fragment where
  code _ _ := loadAt 0 k
  cost _ _ := k+3
  length _ _ _ := by rw [loadAtLen]
  cubic _ := Cubic.const _

def line (d : α → ℕ) (S : α → ℕ → Fin (l+1) → ℤ) (y : Frame.Step d) :=
  S y.1 y.2

structure Recurrence (W : World α) (d : α → ℕ) (S : α → ℕ → Fin (l+1) → ℤ)
    (fs : List (Formula (Fin (l+1)))) (D : ℕ) : Prop where
  counter : ∀ x i, S x i 0 = (↑(d x-i):ℤ)
  size : ∀ x, 2^32 ≤ W.N x → ∀ i ≤ d x, ∀ j, Width.Small (D*precision (W.N x)) (S x i j)
  next : ∀ x, ∀ i < d x, Batch.valid (S x i) fs ∧
    fs.map (Formula.eval (S x i)) = List.ofFn (S x (i+1))

theorem Recurrence.flag (h : Recurrence W d S fs D) (hw : 0 < w)
    (hu : Loaded M k (S x i)) : (M k).val ≠ 0 ↔ i < d x := by
  have he : decode (M k) = (↑(d x-i):ℤ) := (hu 0).trans (h.counter x i)
  rw [uintOfDecoded hw he]
  omega

def loopPart (k : ℕ) {l : ℕ} (fs : List (Formula (Fin l))) :=
  repeatCode (inspect k) (replaceAll k fs)

theorem Recurrence.advance (h : Recurrence W d S fs D) (hk : 20 ≤ k)
    (g : Size (W.N x) w a c) (M : Mem w)
    (hm : k+2*(l+1)+Batch.depth fs ≤ W.N x) (hc : Batch.scale D fs + 3 ≤ c) :
    Advances m (W.N x) (d x) ((loopPart k fs).cost a c)
      ((replaceAll k fs).code a c ⋆ₘ loadAt 0 k) id
      (fun i T ↦ Loaded T k (S x i) ∧ Keeps (W.N x) k M T) := by
  intro i hi s T hr ht
  obtain ⟨h₁,h₂⟩ := h.next _ _ hi
  obtain ⟨r,R,j,hj,hj',hu,hv,he⟩ :=
    transition hk g hr ht.1 h₁ h₂ (h.size x g.large i hi.le) hm hc
  have hp := hu.space
  have hl := loadAtSpec r R 0 (by omega : k < m) hu.tables.room.fits
  refine ⟨_,_,_,hj.seq hl,?_,⟨⟨hu.regs.shift,hu.regs.mask,hu.regs.base⟩,hu.tables⟩,
    ⟨hv,ht.2.chain he le_rfl⟩,h.flag g.positiveWidth hv⟩
  rw [id_eq,id_eq,Nat.mul_succ]
  simp only [loopPart,repeatCode,inspect]
  omega

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
