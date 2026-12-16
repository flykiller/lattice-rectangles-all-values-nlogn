import FastPrepBufferArray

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

def paddedNat (k : ℕ) : Codec ℕ := {
  Codec.unsigned with
  pack := Buffer.pad k
  load := fun h ↦ h.read (Num.const 0) (fun _ ↦ rfl)
}

def metric (k : ℕ) (u : ℕ → ℕ) := (paddedNat k).via u

theorem metricRead (h : Present W (metric k u)) :
    Num W.env (fun x ↦ u (W.N x)) := Packed.view h

theorem metricWidth (k : ℕ) (u : ℕ → ℕ) : FixedWidth (metric k u) (k+1) :=
  fun _ ↦ padLen ..

theorem ofWidth (g : FixedWidth e k) (s : BSize.Record e) : Bound e := by
  refine ⟨g.measured,s,k,fun N hn ↦ ?_⟩
  rw [g]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem metricDigits (k : ℕ) (h : LogWidth u) : BSize.Record (metric k u) := by
  refine ⟨_,h.add (LogWidth.fixed (k+1)),fun N _ ↦ ?_⟩
  change Enclosed (u N+(k+1)) (Buffer.pad k (u N))
  refine ⟨by rw [padLen]; omega,?_⟩
  intro z hz
  simp only [Buffer.pad,List.mem_cons,List.mem_replicate] at hz
  rcases hz with rfl|⟨_,rfl⟩
  · rw [Int.natAbs_natCast]
    omega
  · simp

theorem metricBound (h : Fold a' u' k) (g : BSize.Family a' f') :
    Bound (metric k (fun N ↦ u' (f' N))) := by
  obtain ⟨D,s⟩ := g.uniform
  obtain ⟨L,q⟩ := h.fromSpan (a' := f') id ⟨D,fun x hx ↦ (s x hx).width⟩
  refine ofWidth (metricWidth _ _) (metricDigits _ ?_)
  refine ⟨L,fun N hn ↦ ?_⟩
  have t := q N hn
  simp only [Width.Small,abs_of_nonneg (Int.natCast_nonneg _),id_eq] at t
  exact_mod_cast t

theorem metricMake (h : Fold a' u' k) (g : LinearSpace (a'.via f'))
    (r : Packed W a' (fun x ↦ f' (W.N x))) :
    Makes W (metric k (fun N ↦ u' (f' N))) := by
  obtain ⟨K,b⟩ := g
  apply (h.build r).emit.rescale (K+1)
  intro x hx
  have ht : (a'.pack (f' (W.N x))).length ≤ K*W.N x := b _ hx
  apply le_trans _ (Nat.mul_le_mul_left (K+1)
    (Nat.le_mul_of_pos_right (W.N x) (precisionPos _)))
  rw [Nat.add_mul,one_mul]
  omega

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
