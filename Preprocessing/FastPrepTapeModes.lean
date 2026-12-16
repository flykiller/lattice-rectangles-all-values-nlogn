import FastPrepBufferRows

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


namespace Tapes
open Cells.Setup.Frame
variable {d e : Codec ℕ} {a' : Codec γ} {f' : ℕ → γ}

open Buffer
variable {u' : γ → ℕ} {u : ℕ → ℕ}

variable {family : Bool → Codec ℕ}

theorem Bound.modes (h : ∀ b, Bound (family b)) : Bound (Codec.modes family) :=
  (h false).both (h true)

theorem Makes.modes (a : ∀ b, Bound (family b)) (h : ∀ b, Makes W (family b)) :
    Makes W (Codec.modes family) :=
  (h false).both (a false).measured (h true)

theorem Present.mode (h : Present W (Codec.modes family)) (b : Bool) :
    Present W (family b) := by
  cases b
  · exact (Present.split (d := family false) (e := family true) h).1
  · exact (Present.split (d := family false) (e := family true) h).2

theorem LinearSpace.ofNext (g : ∀ N, 2^32 ≤ N → (e.pack N).length ≤ k*(N+1)) :
    LinearSpace e := by
  refine ⟨k*2,fun N hn ↦ ?_⟩
  rw [Nat.mul_assoc]
  exact (g N hn).trans (Nat.mul_le_mul_left _ (by omega))

theorem LinearSpace.split (a : LinearSpace (d.both e)) :
    LinearSpace d ∧ LinearSpace e := by
  obtain ⟨K,b⟩ := a
  constructor
  · refine ⟨K,fun N hn ↦ ?_⟩
    have := b N hn
    rw [Initial.bothLength] at this
    omega
  · refine ⟨K,fun N hn ↦ ?_⟩
    have := b N hn
    rw [Initial.bothLength] at this
    omega

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
