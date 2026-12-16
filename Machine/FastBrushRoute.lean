import FastBrushBucket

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

namespace Route
variable {s r : ℕ → ℕ} {a' : ℕ → ℕ → ℕ} {f : ℕ → ℕ → VecZ}

def tape (s r : ℕ → ℕ) (a' : ℕ → ℕ → ℕ) (f : ℕ → ℕ → VecZ) :=
  Canopy.VectorBins.code.via (fun N ↦ Canopy.VectorBins.output (s N) (r N) (a' N) (f N))

theorem measured : Measured (tape s r a' f) := Measured.via Canopy.VectorBins.measure _

theorem space (hs : ∀ N, 2^32 ≤ N → s N ≤ C*N) : Tapes.LinearSpace (tape s r a' f) := by
  refine ⟨4*C+7,fun N hn ↦ ?_⟩
  change (Canopy.VectorBins.code.pack (Canopy.VectorBins.output (s N) _ _ _)).length ≤ _
  rw [Canopy.VectorBins.words,Nat.add_mul,Nat.mul_assoc]
  have := hs N hn
  omega

theorem run (hs : Num W.env (fun x ↦ s (W.N x))) (hr : Num W.env (fun x ↦ r (W.N x)))
    (ha : ∀ x, ∀ i < r (W.N x), a' (W.N x) i < s (W.N x))
    (ht : ∀ N, 2^32 ≤ N → 8*s N+6*r N+9 ≤ C*(N*precision N))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < r (W.N (q y))) →
      Num U.env (fun y ↦ a' (U.N y) (i y)) ∧ V U.env (fun y ↦ f (U.N y) (i y))) :
    Issued.Total W (tape s r a' f) := by
  have hp (π : VecZ → ℤ)
      (g : ∀ {β : Type} {U : World β} {u : β → VecZ}, V U.env u → Z U.env (fun x ↦ π (u x))) :
      Bins.Inputs W (fun x ↦ s (W.N x)) (fun x ↦ r (W.N x))
        (fun x ↦ a' (W.N x)) (fun x i ↦ π (f (W.N x) i)) := by
    refine ⟨hs,hr,ha,?_⟩
    intro β U q i v hi hl
    obtain ⟨hb,hf⟩ := step v hi hl
    rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hb hf
    exact ⟨hb,g hf⟩
  refine Issued.total (Canopy.VectorBins.run (f:=fun x ↦ f (W.N x))
    (hp Prod.fst (fun h ↦ h.re)) (hp Prod.snd (fun h ↦ h.im))) C ?_
  intro x hn
  rw [Canopy.VectorBins.cost]
  exact ht _ hn

theorem get (u : Tapes.Present W (tape s r a' f)) (hi : Num W.env n)
    (hl : ∀ x, n x < s (W.N x)) :
    V W.env (fun x ↦ Canopy.VectorBins.value (r (W.N x)) (a' (W.N x)) (f (W.N x)) (n x)) :=
  Canopy.VectorBins.read (p:=fun x ↦ s (W.N x)) (n:=fun x ↦ r (W.N x))
    (A:=fun x ↦ a' (W.N x)) (f:=fun x ↦ f (W.N x)) u hi hl

end Route
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
