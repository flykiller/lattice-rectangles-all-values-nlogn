import FastPrepFrame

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

/-- All input-dependent repetitions are accounted for by t. Only a fixed
    multiplier and the instruction text may depend on the word multiplier. -/
def Performs (X : Frame α) (v : α → Image) (t : α → ℕ) (u : Fragment) (L C : ℕ) :=
  ∀ x, X.Sound x → L ≤ X.N x → ∀ {w a c : ℕ} {s : Bank w} {M : Mem w},
    C ≤ c → Size (X.N x) w a c → Ready (X.space x) (X.N x) s M → X.Matches x M →
    ∃ r T b, Run (X.space x) (u.code a c) s M r T b ∧ b ≤ u.cost a c * t x ∧
      Ready (X.space x) (X.N x) r T ∧ (X.change v).Matches x T

def Builds (X : Frame α) (v : α → Image) (t : α → ℕ) : Prop :=
  ∃ (u : Fragment) (L C : ℕ), X.Performs v t u L C

theorem Builds.pull (h : X.Builds v t) (q : β → α) :
    (X.pull q).Builds (fun y ↦ v (q y)) (fun y ↦ t (q y)) := by
  obtain ⟨u,L,C,h⟩ := h
  refine ⟨u,L,C,?_⟩
  intro y hs hl w a c s M hc g hr hm
  obtain ⟨r,T,b,hb,ht,hr',hh⟩ :=
    h (q y) ⟨hs.large,hs.room⟩ hl hc g hr ⟨hm.input,hm.data⟩
  exact ⟨r,T,b,hb,ht,hr',hh.input,hh.data⟩

theorem Builds.eq (h : X.Builds v t)
    (hv : ∀ x, X.Sound x → ∀ i, base (X.N x) ≤ i → i < X.space x → v x i = u x i) :
    X.Builds u t := by
  obtain ⟨z,L,C,h⟩ := h
  refine ⟨z,L,C,?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨r,T,b,hb,ht,hr',hh⟩ := h x hs hl hc g hr hm
  refine ⟨r,T,b,hb,ht,hr',hh.input,?_⟩
  intro i hi hx
  exact (hh.data i hi hx).trans (congrArg (fun y : ℤ ↦ (y:Word w)) (hv x hs i hi hx))

theorem Builds.bound (h : X.Builds v t) (he : ∀ x, X.Sound x → t x ≤ r x) :
    X.Builds v r := by
  obtain ⟨z,L,C,h⟩ := h
  refine ⟨z,L,C,?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨y,T,b,hb,ht,hr',hh⟩ := h x hs hl hc g hr hm
  exact ⟨y,T,b,hb,ht.trans (Nat.mul_le_mul_left _ (he x hs)),hr',hh⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
