import FastCookScalars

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

variable {A : ℕ → Array ℤ}

theorem scalarScan (hs : Num W.env (fun x ↦ (A (W.N x)).size))
    (hl : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (start : Z W.env (fun x ↦ (A (W.N x)).getD 0 0))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y+1 < (A (U.N y)).size) →
      Z U.env (fun y ↦ (A (U.N y)).getD (i y) 0) →
      Z U.env (fun y ↦ (A (U.N y)).getD (i y+1) 0)) :
    Tapes.Makes W (scalarColumn A) := by
  have hw : Sequential W Codec.signed 0 (fun x ↦ A (W.N x)) (fun _ ↦ 1) := by
    refine ⟨hs,(Fields.single start).writer.emit,?_⟩
    intro β U q i v hi hu g
    have hr : Z U.env (fun y ↦ (A (U.N y)).getD (i y) 0) :=
      (g.eq (b:=fun y ↦ (A (U.N y)).getD (i y) 0) (fun y ↦ by rw [v.size])).view
    have hh := step v hi (fun y => by rw [v.size];exact hu y) hr
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hh
    exact (Fields.single hh).writer.emit
  apply Tapes.Makes.ofLinear (k:=5*k+1)
  apply (hw.emit FixedWidth.signed.measured).bound
  intro x hn
  have := hl _ hn
  rw [Nat.add_mul (5*k),Nat.mul_assoc]
  omega

def prefixes (K : ℕ) (f : ℕ → ℤ) := Array.ofFn fun i : Fin (K+1) ↦ ∑ j ∈ Finset.range i.val, f j

theorem prefixSize (K : ℕ) (f : ℕ → ℤ) : (prefixes K f).size = K+1 := Array.size_ofFn

theorem prefixRead (f : ℕ → ℤ) (hi : i ≤ K) :
    (prefixes K f).getD i 0 = ∑ j ∈ Finset.range i, f j := by
  simp [prefixes,Array.getD_eq_getD_getElem?,Nat.lt_succ_iff.mpr hi]

theorem prefixNext (f : ℕ → ℤ) (hi : i < K) :
    (prefixes K f).getD (i+1) 0 = (prefixes K f).getD i 0 + f i := by
  rw [prefixRead f hi,prefixRead f hi.le,Finset.sum_range_succ]

theorem prefixZero (K : ℕ) (f : ℕ → ℤ) : (prefixes K f).getD 0 0 = 0 := by
  rw [prefixRead f (Nat.zero_le _)]
  simp
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
