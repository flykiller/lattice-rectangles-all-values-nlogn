import FastPrepFirst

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

open World World.Directory
namespace Initial
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points


theorem price (N : ℕ) (u : Fragment) (a c : ℕ) :
    u.cost a c * (2*N.sqrt+1) ≤ (u.cost a c*2)*(N+1)*precision N := by
  rw [Nat.mul_assoc (u.cost a c) 2]
  have : 2*N.sqrt+1 ≤ 2*(N+1) := by have := Nat.sqrt_le_self N; omega
  exact (Nat.mul_le_mul_left _ this).trans (Nat.le_mul_of_pos_right _ (precisionPos N))

attribute [local irreducible] extent words layout common

theorem prepare : ∃ (u : Fragment) (L C : ℕ),
    ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c → extent N ≤ m →
      Fills N m w (u.cost a c*2) (u.code a c)
        (fun T ↦ ArithmeticTables m N (digitBits N) T ∧ HeaderStored N T) := by
  obtain ⟨u,L,C,t⟩ := firstCost
  refine ⟨u,L,C,?_⟩
  intro N m a c w hL hC g hm s M hr hb
  have hx := inputSound g.large hm M
  obtain ⟨r,T,b,hd,ht,hu,hv⟩ :=
    t (fromMemory hm M) hx hL hC g hr (inputMatches hm hb)
  have he : first.Matches (fromMemory hm M) T := ⟨hv.input,hv.data⟩
  have hh : b ≤ u.cost a c * (2*N.sqrt+1) := ht
  have hpos : HeaderStored N T := firstMatches (x := fromMemory hm M) he hx
  refine ⟨r,T,b,?_,?_,?_,hpos⟩
  · exact hd
  · exact hh.trans (price N u a c)
  · exact hu.tables

end Initial
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
