import FastPrepWrite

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

namespace Frame

theorem idle (X : Frame α) : X.Builds X.data (fun _ ↦ 1) := by
  refine ⟨script [],0,0,?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨t,T,b,hb,ht,hr',rfl⟩ := scriptWorks g hr (us := []) (Nat.zero_le _)
  exact ⟨_,_,_,hb,by rw [Nat.mul_one]; exact ht,hr',hm.input,hm.data⟩

theorem Builds.compose (h : X.Builds v t) (j : (X.change v).Builds u r)
    (ht : ∀ x, X.Sound x → t x ≤ p x) (hr : ∀ x, X.Sound x → r x ≤ p x) :
    X.Builds u p := by
  obtain ⟨y,L,C,hy⟩ := h.bound ht
  obtain ⟨z,R,D,hz⟩ := j.bound (r := p) (fun x hx ↦ hr x ⟨hx.large,hx.room⟩)
  refine ⟨y.seq z,max L R,max C D,?_⟩
  intro x hs hl w a c s M hc g h₁ h₂
  obtain ⟨s',M',i,hi,ht',h₃,h₄⟩ := hy x hs (by omega) (by omega) g h₁ h₂
  obtain ⟨s'',M'',j,hj,hr',h₅,h₆⟩ :=
    hz x ⟨hs.large,hs.room⟩ (show R ≤ X.N x by omega) (by omega) g h₃ h₄
  refine ⟨s'',M'',_,hi.seq hj,?_,h₅,h₆.input,h₆.data⟩
  change _ ≤ (y.cost a c+z.cost a c)*p x
  rw [Nat.add_mul]
  exact Nat.add_le_add ht' hr'

theorem Builds.next (h : X.Builds v t) (j : (X.change v).Builds u t) :
    X.Builds u t := h.compose j (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

theorem Builds.seq (h : X.Builds v t) (j : (X.change v).Builds u r) :
    X.Builds u (fun x ↦ t x + r x) :=
  h.compose j (fun _ _ ↦ Nat.le_add_right _ _) (fun _ _ ↦ Nat.le_add_left _ _)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
