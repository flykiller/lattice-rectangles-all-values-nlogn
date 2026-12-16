import FastBrushPacket

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 150000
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
namespace Feed
open Chunk
variable {I B : α → ℕ} {ord : Bool}

theorem seedBound (N i : ℕ) (dir : Bool) :
    0 ≤ seed N i dir ∧ seed N i dir ≤ (Chunk.nodeCount N:ℤ)*degree N i := by
  let d : ℤ := degree N i
  let t : ℤ := TwoPass.widthZ N
  let v : ℤ := ↑(MainFFT.len N * val (key N i))
  have hd : 0 < d := Int.natCast_pos.mpr (Nat.succ_pos _)
  have ht : 1 ≤ t := by unfold t; rw [widthEq,wideWidth];omega
  have ha := Int.emod_nonneg v hd.ne'
  have hb := Int.emod_lt_of_pos v hd
  have hc : d ≤ t*d := le_mul_of_one_le_left hd.le ht
  have he : (Chunk.nodeCount N:ℤ)*degree N i = 2*(t*d) := by
    rw [Chunk.nodeCount];push_cast;unfold t d;ring
  rw [he]
  change 0 ≤ (if dir then t*d-v%d else v%d+(t-1)*d) ∧
    (if dir then t*d-v%d else v%d+(t-1)*d) ≤ 2*(t*d)
  rw [sub_mul,one_mul]
  split <;> omega

theorem digitsBound {A D : ℤ} {b : ℕ} (hd : 0 < D) (ha : 0 ≤ A) (hb : A ≤ m*D)
    (hj : j ≤ m) : |TwoPass.digitsAt b A D j| ≤ (2:ℤ)^(1+3*m+b) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have ha' : (0:ℝ) ≤ A := by exact_mod_cast ha
  have ht := (passBounds (a:=A) b hd rfl (div_nonneg ha' hd'.le)
    ((div_le_iff₀ hd').mpr (by exact_mod_cast hb)) hj).2.2
  rw [TwoPass.value,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^b),
    div_le_iff₀ (by positivity : 0 < (2:ℝ)^b),TwoPass.cap] at ht
  have hr : |(TwoPass.digitsAt b A D j:ℝ)| ≤ (2:ℝ)^(1+3*m+b) := by
    rw [pow_add,pow_add,pow_one]
    exact ht
  exact_mod_cast hr

def pass (N i : ℕ) (dir : Bool) :=
  Line.scan ((2:ℤ)^(MainFFT.bits N+(12*TwoPass.widthZ N+5*precision N+26)))
    (TwoPass.advance (seed N i dir) (degree N i)) (Chunk.nodeCount N-1)

theorem passEq (N i : ℕ) (dir : Bool) : pass N i dir =
    Line.scan ((2:ℤ)^bitsIn N) (TwoPass.advance (seed N i dir) (degree N i)) (Chunk.nodeCount N-1) := by
  simp only [pass,widthEq,bitsIn,TwoPass.guard]

theorem size (N i : ℕ) (dir : Bool) : (pass N i dir).size = Chunk.nodeCount N := by
  rw [pass,Line.scanSize,Nat.sub_add_cancel (nodesPos N)]

theorem scanAt (b : ℕ) (u v : ℤ) (hj : j ≤ m) :
    (Line.scan ((2:ℤ)^b) (TwoPass.advance u v) m).getD j (2^b) =
      TwoPass.digitsAt b u v j :=
  Line.scanEq _ _ (TwoPass.digitsAt b u v) rfl (fun _ ↦ rfl) hj

theorem get (N i : ℕ) (dir : Bool) (hj : j < Chunk.nodeCount N) :
    (pass N i dir).getD j 0 = TwoPass.digitsAt (bitsIn N) (seed N i dir) (degree N i) j := by
  have hu : j < (pass N i dir).size := by rw [size]; exact hj
  have he : (pass N i dir).getD j 0 = (pass N i dir).getD j (2^bitsIn N) := by
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hu,Option.getD_some]
  rw [he,passEq]
  exact scanAt (bitsIn N) (seed N i dir) (degree N i) (by omega)

theorem bounded (hn : 2^32 ≤ N) (i : ℕ) (dir : Bool) (hj : j < Chunk.nodeCount N) :
    |(pass N i dir).getD j 0| ≤ (2:ℤ)^(617*precision N) := by
  rw [get N i dir hj]
  have hr := seedBound N i dir
  refine (digitsBound (b:=bitsIn N) (A:=seed N i dir) (D:=degree N i) (Int.natCast_pos.mpr (Nat.succ_pos _)) hr.1 hr.2 hj.le).trans ?_
  apply pow_le_pow_right₀ (by decide)
  have := nodesBound (N:=N) (by omega)
  have := inputWidth (N:=N) (by omega)
  have := precisionPos N
  omega

end Feed
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
