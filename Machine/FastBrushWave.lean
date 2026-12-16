import FastBrushMultiple

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Wave
open Line.ZTransform (load)
variable {I J : α → ℕ} {R : ℕ → Spectrum.Job} {ord : Bool}

def tape (R : ℕ → Spectrum.Job) := Spectrum.layout.via R
def out (R : ℕ → Spectrum.Job) (N : ℕ) := (R N).output

theorem measure : Measured (tape R) := Measured.via Spectrum.measure _

theorem space (hs : ∀ N, 2^32 ≤ N → (R N).length ≤ K*N) : Tapes.LinearSpace (tape R) := by
  refine ⟨6*K+5,fun N hn ↦ ?_⟩
  change (Spectrum.layout.pack (R N)).length ≤ _
  rw [Spectrum.space,Nat.add_mul,Nat.mul_assoc]
  have := hs N hn
  omega

theorem issue (hs : ∀ N, 2^32 ≤ N → (R N).length ≤ K*N)
    (hd : ∀ N, 2^32 ≤ N → (R N).depth ≤ C*precision N)
    (ha : Spectrum.Access W (fun x ↦ R (W.N x))) : Issued.Total W (tape R) := by
  obtain ⟨u,v,_⟩ := Spectrum.run ha
  refine Issued.total ⟨u.emit,v⟩ (17*K*(C+1)) ?_
  intro x hn
  have hh : (R (W.N x)).depth+1 ≤ (C+1)*precision (W.N x) := by
    rw [Nat.add_mul,one_mul]
    have := hd _ hn
    have := precisionPos (W.N x)
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 17 (hs _ hn)) hh).trans_eq (by ring)

theorem read (a : Tapes.Present W (tape R)) (hi : Num W.env I) :
    V W.env (fun x ↦ load (out R (W.N x)) (I x)) := by
  have hv : Tapes.Present W (Arena.column (out R)) :=
    Spectrum.done (R:=fun x ↦ R (W.N x)) a
  exact Arena.indexed hv hi

end Wave
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
