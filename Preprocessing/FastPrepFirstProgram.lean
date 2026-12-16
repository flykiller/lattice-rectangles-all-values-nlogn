import FastPrepFirstRun

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 65000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World World.Directory
namespace Initial
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points


attribute [local irreducible] extent words layout common

def Result (program : Program) (C N w m : ℕ) :=
  Fits program N w m ∧
  ∃ (st : State w) (j b : ℕ), Runs program m (init w N) st j b ∧
    j ≤ C*(N+1)*precision N ∧ b ≤ 6*w*j ∧
      ArithmeticTables m N (digitBits N) st.mem ∧ HeaderStored N st.mem

theorem codeRoom (u : Fragment) (c : ℕ) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → (boot ⋆ₘ u.code a c).len < 2^(a*precision N) := by
  obtain ⟨B,hb⟩ := ((Cubic.const boot.len).add (u.cubic c)).room
  refine ⟨max B (divideWidth c)+1,?_⟩
  intro a ha
  refine ⟨by omega,?_⟩
  intro N hn
  rw [Code.len]
  exact (Nat.add_le_add_left (u.length a c (by omega)) _).trans_lt (hb a (by omega) N hn)

theorem runHeader :
    ∃ L B, ∀ a ≥ B, ∃ program C, ∀ N, 2^32 ≤ N → L ≤ N →
      ∀ m, extent N ≤ m → m ≤ 2^(a*precision N) → Result program C N (a*precision N) m := by
  obtain ⟨u,L,C,t⟩ := prepare
  let c := C+1
  obtain ⟨B,h⟩ := codeRoom u c
  refine ⟨L,B,?_⟩
  intro a ha
  obtain ⟨hd,hb⟩ := h a ha
  have hc : 0 < c := Nat.succ_pos _
  have he := (widthFacts hc hd).1
  refine ⟨(boot ⋆ₘ u.code a c).program,114+u.cost a c*2,?_⟩
  intro N hn hl m hm hw
  have hz : Size N (a*precision N) a c := ⟨hn,hc,hd,rfl⟩
  have hr : divisionSpace N ≤ m :=
    (show divisionSpace N ≤ extent N by rw [extent]; exact Nat.le_add_right _ _).trans hm
  obtain ⟨s,M,j,hj,hj',hp⟩ := joined hn he rfl hr hw (t hl (Nat.le_succ C) hz hm)
  have hg := (tableRoom hn he (show a*precision N = a*precision N from rfl)).1
  unfold divisionSpace at hr
  obtain ⟨b,ht,ht'⟩ := hj.finish (by omega) (by omega)
  exact ⟨Code.fits (by omega) (by omega) hw (hb N hn),_,_,_,ht,hj',ht',hp⟩

end Initial
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
