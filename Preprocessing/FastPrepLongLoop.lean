import FastPrepSortSweep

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


variable {l D B T' : ℕ} {d : α → ℕ} {S : α → ℕ → Fin (l+1) → ℤ}
variable {fs : List (Formula (Fin (l+1)))}

def Within (T' : ℕ) (u : Fragment) (a c m N : ℕ) (s : Bank w) (M : Mem w)
    (P : Mem w → Prop) : Prop :=
  ∃ t T b, Run m (u.code a c) s M t T b ∧ b ≤ u.cost a c*T' ∧
    Ready m N t T ∧ P T

theorem Within.weaken (h : Within T' u₁ a c m N s M P) (hp : ∀ T, P T → Q T) :
    Within T' u₁ a c m N s M Q := by
  obtain ⟨r,T,b,hd,ht,hr,he⟩ := h
  exact ⟨r,T,b,hd,ht,hr,hp T he⟩

theorem Within.seq (h : Within T' u₁ a c m N s M P)
    (j : ∀ t T, Ready m N t T → P T → Within T' u₂ a c m N t T Q) :
    Within T' (u₁.seq u₂) a c m N s M Q := by
  obtain ⟨r,T,b,hd,ht,hr,hp⟩ := h
  obtain ⟨z,U,i,hu,hi,hz,hq⟩ := j r T hr hp
  refine ⟨z,U,_,hd.seq hu,?_,hz,hq⟩
  rw [Fragment.seq,Nat.add_mul]
  exact Nat.add_le_add ht hi

theorem Work.lift (h : Work u₁ a c m N s M P) (ht : precision N ≤ T') :
    Within T' u₁ a c m N s M P := by
  obtain ⟨r,T,b,hd,hc,hr,hp⟩ := h
  exact ⟨r,T,b,hd,hc.trans (Nat.mul_le_mul_left _ ht),hr,hp⟩

theorem loopPay {i j : ℕ} (ht : i+1 ≤ T')
    (hj : j ≤ 1 + (loopPart k fs).cost a c * i) :
    k+3+j ≤ (loopPart k fs).cost a c * T' := by
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  let F := (loopPart k fs).cost a c
  have hh : k+3+1 ≤ F := by simp only [F,loopPart,repeatCode,inspect]; omega
  rw [Nat.mul_succ]
  unfold F at hh
  omega

theorem Recurrence.extended (h : Recurrence W d S fs D) (hk : 20 ≤ k)
    (g : Size (W.N x) w a c) (hr : Ready m (W.N x) s M)
    (hm : k+2*(l+1)+Batch.depth fs ≤ W.N x) (hc : Batch.scale D fs + 3 ≤ c)
    (hl : d x+1 ≤ T') (hu : Loaded M k (S x 0)) :
    Within T' (loopPart k fs) a c m (W.N x) s M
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
  exact ⟨t,T,_,hd.seq hj,loopPay hl hj',ht,hv⟩

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
