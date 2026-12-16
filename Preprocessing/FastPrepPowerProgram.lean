import FastPrepCenterValues

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 160000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace CenterValues
open Nodal (orders)
open Frame.Moments (charge width)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits

noncomputable def lower (N : ℕ) :=
  World.join (Codec.pillars.pack (queryRows N).powers)
    (Codec.scalars.pack (queryRows N).kernel.weights)

noncomputable def lowerTime (N : ℕ) :=
  (charge N.sqrt+3)*(orders+1)+1+precision N+1

theorem writer (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Frame.Writer W (fun x ↦ lower (W.N x)) (fun x ↦ lowerTime (W.N x)) := by
  apply ((Frame.Moments.all r orders).join (weights h).writer).eq
  intro x
  simp only [lower,queryRows,InterpWidth.tables]

theorem length (N : ℕ) :
    (lower N).length = orders+1+(orders+1)*Frame.Moments.width N.sqrt+1+5+1 := by
  rw [lower,World.join,List.length_cons,List.length_append,CenterValues.width]
  simp only [queryRows,InterpWidth.tables,Frame.Moments.size]

theorem size (N : ℕ) : (lower N).length ≤ (6*(orders+1)+7)*(N+1) := by
  rw [length]
  have h : Frame.Moments.width N.sqrt ≤ 5*(N+1) := by
    have := Nat.sqrt_le_self N
    unfold Frame.Moments.width
    omega
  have hh := Nat.mul_le_mul_left (orders+1) h
  nlinarith only [hh,Nat.zero_le N,Nat.zero_le (N*orders)]

theorem cost (N : ℕ) : lowerTime N ≤ (14*(orders+1)+3)*(N+1)*precision N := by
  have h : charge N.sqrt+3 ≤ 14*(N+1) := by
    have := Nat.sqrt_le_self N
    unfold Frame.Moments.charge
    omega
  have hp := precisionPos N
  have ht := Nat.mul_le_mul_right (orders+1) h
  have hv := Nat.le_mul_of_pos_right (14*(orders+1)*(N+1)) hp
  have hw := Nat.le_mul_of_pos_left (precision N) (Nat.succ_pos N)
  unfold lowerTime
  nlinarith only [ht,hv,hw,hp]

end CenterValues
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
