import FastCookWrite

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

variable {A : ℕ → Array ℤ} {D : ℕ → ℕ} {I : α → ℕ}

def scalarColumn (A : ℕ → Array ℤ) := (Codec.signed.array 0).via A

theorem scalarFamily (hb : BSize.Linear D)
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (ha : ∀ N, 2^32 ≤ N → ∀ i < (A N).size, |(A N).getD i 0| ≤ 2^(D N)) :
    BSize.Family (Codec.signed.array 0) A := by
  refine ⟨_,BSize.cost ((LogWidth.fixed k).mul BSize.identity) hb.power,fun N hn => ?_⟩
  apply Enclosed.arrayD (d:=Codec.signed) 0 _ (hs N hn)
  intro i hi
  apply Enclosed.single _ (by exact Nat.one_le_pow _ _ (by decide))
  have ht := ha N hn i hi
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

theorem scalarBound (hb : BSize.Linear D)
    (hs : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (ha : ∀ N, 2^32 ≤ N → ∀ i < (A N).size, |(A N).getD i 0| ≤ 2^(D N)) :
    Tapes.Bound (scalarColumn A) := by
  apply Tapes.Bound.ofFamily (k:=2*k+1) (Measured.array FixedWidth.signed.measured 0) (scalarFamily hb hs ha)
  intro N hn
  change (Codec.signed.arrayWords _).length ≤ _
  rw [FixedWidth.signed.length,Nat.add_mul,Nat.mul_assoc]
  have := hs N hn
  omega

theorem scalarRead (hs : Tapes.Present W (scalarColumn A)) (hi : Num W.env I) :
    Z W.env (fun x ↦ (A (W.N x)).getD (I x) 0) := by
  have ht : Codec.signed.ArrayView W (fun x ↦ A (W.N x)) := (Tapes.Present.via hs).view
  exact ht.getD hi 0

theorem scalarWrite (hs : Num W.env (fun x ↦ (A (W.N x)).size))
    (hl : ∀ N, 2^32 ≤ N → (A N).size ≤ k*N)
    (a : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (A (U.N y)).size) →
      Z U.env (fun y ↦ (A (U.N y)).getD (i y) 0)) :
    Tapes.Makes W (scalarColumn A) := by
  have hw : Writer W (fun x ↦ Codec.signed.arrayWords (A (W.N x)))
      (fun x ↦ (1+3)*(A (W.N x)).size+1) := by
    apply Writer.each (t:=fun _ => 1) (deflt:=0) FixedWidth.signed hs
    intro β U q i v hi hu
    have hh := a v hi (fun y => by rw [v.size];exact hu y)
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hh
    exact (Fields.single hh).writer
  apply Tapes.Makes.ofLinear (k:=4*k+1)
  apply hw.emit.bound
  intro x hn
  have := hl _ hn
  rw [Nat.add_mul (4*k),Nat.mul_assoc]
  omega
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
