import FastPrepInstalled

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

def guardValue (u : Fragment) : Fragment where
  code a c := u.code a c ⋆ₘ loadAt 0 20
  cost a c := u.cost a c + 23
  length a c ha := by
    rw [Code.len,loadAtLen]
    exact Nat.add_le_add (u.length a c ha) le_rfl
  cubic c := (u.cubic c).add (Cubic.const _)

namespace Frame
variable {b : α → Prop} [∀ x, Decidable (b x)]

def Checks (X : Frame α) (b : α → Prop) (u : Fragment) (L C : ℕ) : Prop :=
  ∀ x, X.Sound x → L ≤ X.N x → ∀ {w a c : ℕ} {s : Bank w} {M : Mem w},
    C ≤ c → Size (X.N x) w a c → Ready (X.space x) (X.N x) s M → X.Matches x M →
    ∃ r T d, Run (X.space x) (u.code a c) s M r T d ∧ d ≤ u.cost a c ∧
      Ready (X.space x) (X.N x) r T ∧ X.Matches x T ∧ ((r 0).val ≠ 0 ↔ b x)

theorem check (h : Z X.world.env (fun x ↦ if b x then 1 else 0)) :
    ∃ u L C, X.Checks b u L C := by
  obtain ⟨u,L,C,t⟩ := (World.realize h).build 20 le_rfl
  refine ⟨guardValue u,L,C,?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨r,T,d,hd,hh,ht,he,hk⟩ := t x hl hc g hr ⟨hs,rfl,hm⟩
  have hn := hs.large
  have hu := loadAtSpec r T 0 ((show 20 < X.N x by omega).trans ht.space) ht.tables.room.fits
  refine ⟨_,_,_,hd.seq hu,Nat.add_le_add hh le_rfl,
    ⟨⟨ht.regs.shift,ht.regs.mask,ht.regs.base⟩,ht.tables⟩,hm.keep le_rfl hk hs.large,?_⟩
  change (T 20).val ≠ 0 ↔ b x
  by_cases hx : b x
  · simp only [hx,↓reduceIte,Int.cast_one] at he
    rw [he,oneVal g.positiveWidth]
    exact iff_of_true (by decide) hx
  · simp only [hx,↓reduceIte,Int.cast_zero] at he
    rw [he]
    exact iff_of_false (by exact fun hh ↦ hh rfl) hx

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
