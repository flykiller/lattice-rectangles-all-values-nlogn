import FastCanopyMesh
import FastLedgerTabLength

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Mesh
variable {E : Codec γ} {z : γ} {I J R : α → ℕ}
variable {f : α → ℕ → ℕ → ℕ → γ}

theorem lineBound {f : Fin k → γ} (h : ∀ i, (E.pack (f i)).length ≤ L) :
    (E.arrayWords (Array.ofFn f)).length ≤ line k L := by
  let c := fun j ↦ if hj : j < k then (E.pack (f ⟨j,hj⟩)).length else 0
  rw [tabLength E f c (fun i ↦ by simp [c]),line]
  have hu : ∑ j ∈ range k, c j ≤ ∑ _ ∈ range k, L := sum_le_sum (fun j hj ↦ by
    simpa only [c,dite_eq_left (mem_range.mp hj)] using h ⟨j,mem_range.mp hj⟩)
  rw [sum_const,card_range,smul_eq_mul] at hu
  rw [Nat.add_mul,Nat.mul_comm L k]
  omega

theorem size {f : ℕ → ℕ → ℕ → γ} (h : ∀ i j r, (E.pack (f i j r)).length ≤ L) :
    ((layout E z).pack (matrix m a k f)).length ≤ cost m a k L := by
  refine lineBound (E:=(E.array z).array #[]) (f:=fun i : Fin m ↦
    Array.ofFn fun j : Fin a ↦ Array.ofFn fun r : Fin k ↦ f i.val j.val r.val)
    (L:=line a (line k L)) ?_
  intro i
  exact lineBound (E:=E.array z) (L:=line k L) (f:=fun j : Fin a ↦
    Array.ofFn fun r : Fin k ↦ f i.val j.val r.val) (fun j ↦
    lineBound (E:=E) (f:=fun r : Fin k ↦ f i.val j.val r.val) (fun r ↦ h _ _ _))

def factor (d b : ℕ) := (b+3)*d+9

theorem budget {b r F : ℕ} (hm : 0 < m) (ha' : 0 < a) (hr : 0 < r) (ht : L ≤ b*r)
    (hs : m*a*r ≤ F*N) : cost m a k L ≤ (factor k b*F)*N := by
  have ha : L+3 ≤ (b+3)*r := by rw [Nat.add_mul]; omega
  have hb : (L+3)*k + 4 ≤ ((b+3)*k + 4)*r := by
    have := Nat.mul_le_mul_right k ha
    rw [Nat.add_mul _ 4 r,Nat.mul_right_comm (b+3) k r]
    omega
  have hs' : m ≤ m*a*r :=
    (Nat.le_mul_of_pos_right _ ha').trans (Nat.le_mul_of_pos_right _ hr)
  calc
    _ = ((L+3)*k+4)*(m*a)+4*m+1 := by unfold cost line;ring
    _ ≤ (((b+3)*k+4)*r)*(m*a)+4*m+1 := by gcongr
    _ ≤ factor k b*(m*a*r) := by
      rw [show (((b+3)*k+4)*r)*(m*a) = ((b+3)*k+4)*(m*a*r) by ring,
        factor, show (b+3)*k+9 = (b+3)*k+4+5 by omega,Nat.add_mul _ 5 (m*a*r)]
      omega
    _ ≤ _ := by rw [Nat.mul_assoc (factor k b) F N];exact Nat.mul_le_mul_left _ hs

end Mesh
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
