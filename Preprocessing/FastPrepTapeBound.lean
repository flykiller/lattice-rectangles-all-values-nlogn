import FastPrepLiftLevels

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

def LinearSpace (e : Codec ℕ) :=
  ∃ K : ℕ, ∀ N, 2^32 ≤ N → (e.pack N).length ≤ K*N

structure Bound (e : Codec ℕ) : Prop where
  measured : Measured e
  digits : BSize.Record e
  memory : LinearSpace e

theorem Bound.ofFamily (m : Measured a') (h : BSize.Family a' f')
    (s : ∀ N, 2^32 ≤ N → (a'.pack (f' N)).length ≤ k*N) : Bound (a'.via f') :=
  ⟨m.via _,h,⟨k,s⟩⟩

theorem LinearSpace.both (a : LinearSpace d) (b : LinearSpace e) :
    LinearSpace (d.both e) := by
  obtain ⟨L,h⟩ := a
  obtain ⟨R,g⟩ := b
  refine ⟨L+R+1,fun N hn ↦ ?_⟩
  change ((d.pair e).pack (N,N)).length ≤ _
  rw [Codec.pairLength,Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (h N hn) (g N hn)) (by omega)

theorem Bound.both (a : Bound d) (b : Bound e) : Bound (d.both e) :=
  ⟨Measured.via (Measured.pair b.measured d) _,a.digits.both b.digits,a.memory.both b.memory⟩

def Present (W : World α) (e : Codec ℕ) := Packed W e W.N

theorem Present.extend (h : Present W e) (v : Extends U W q) : Present U e :=
  (Packed.extend h v).eq (fun _ ↦ (v.size _).symm)

theorem Present.split (h : Present W (d.both e)) : Present W d ∧ Present W e :=
  Packed.split (e := d) (d := e) (z := fun x ↦ (W.N x,W.N x)) h

theorem Present.via (h : Present W (a'.via f')) : Packed W a' (fun x ↦ f' (W.N x)) := h

end Tapes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
