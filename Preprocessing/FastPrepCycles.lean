import FastPrepRecurrence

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


def allow (u : Fragment) (B : ℕ) : Fragment where
  code := u.code
  cost a c := (B+1)*u.cost a c
  length a c ha :=
    (u.length a c ha).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos B))
  cubic c := (u.cubic c).times _

theorem fee {i j : ℕ} (ht : i ≤ B*precision N)
    (hj : j ≤ 1 + (loopPart k fs).cost a c * i) :
    k+3+j ≤ (allow (loopPart k fs) B).cost a c * precision N := by
  let F := (loopPart k fs).cost a c
  have hh : k+3+1 ≤ F := by simp only [F,loopPart,repeatCode,inspect]; omega
  have hl := Nat.mul_le_mul_left F ht
  have hp := Nat.le_mul_of_pos_right F (precisionPos N)
  change k+3+j ≤ (B+1)*F*precision N
  rw [Nat.mul_comm (B+1),Nat.mul_assoc,Nat.succ_mul,Nat.mul_add]
  change j ≤ 1+F*i at hj
  omega

theorem Recurrence.run (h : Recurrence W d S fs D) (hk : 20 ≤ k)
    (g : Size (W.N x) w a c) (hr : Ready m (W.N x) s M)
    (hm : k+2*(l+1)+Batch.depth fs ≤ W.N x) (hc : Batch.scale D fs + 3 ≤ c)
    (hl : d x ≤ B*precision (W.N x)) (hu : Loaded M k (S x 0)) :
    Work (allow (loopPart k fs) B) a c m (W.N x) s M
      (fun T ↦ Loaded T k (S x (d x)) ∧ Keeps (W.N x) k M T) := by
  have hp := hr.space
  have hd := loadAtSpec s M 0 (by omega : k < m) hr.tables.room.fits
  let r := set (scratch s k) 0 (M k)
  have he : Ready m (W.N x) r M :=
    ⟨⟨hr.regs.shift,hr.regs.mask,hr.regs.base⟩,hr.tables⟩
  have hg := h.advance (m := m) hk g M hm hc
  obtain ⟨t,T,j,hj,hj',ht,hv⟩ :=
    repeatFrom hg (Nat.zero_add _) he ⟨hu,fun _ _ _ ↦ rfl⟩ (h.flag g.positiveWidth hu)
  rw [id_eq,id_eq,Nat.mul_zero,Nat.add_zero] at hj'
  exact ⟨t,T,_,hd.seq hj,fee hl hj',ht,hv⟩

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
