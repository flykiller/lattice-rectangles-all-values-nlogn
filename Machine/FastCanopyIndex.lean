import FastCanopyGrid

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

def freq (N i : ℕ) := i / stride N + 1
def lap (N i : ℕ) := (i % stride N) / width N (freq N i)
def base (N i : ℕ) := Sweep.firstAt N (freq N i,lap N i)
def point (N i : ℕ) := base N i + i % stride N % width N (freq N i)
def alive (N i : ℕ) := point N i < grid N ∧ point N i ≤ Sweep.lastAt N (freq N i,lap N i)

instance (N i : ℕ) : Decidable (alive N i) := by unfold alive; infer_instance

def code (N u j : ℕ) := stride N * (j-1) +
  (width N j * Sweep.turn N u j + (u - Sweep.firstAt N (j,Sweep.turn N u j)))

variable {u : ℕ}

theorem memKey (hn : 2 ≤ N) : j ∈ Safe.keys N u ↔ 1 ≤ j ∧ j < 2*N.sqrt ∧ chosen N u j = true := by
  rw [Safe.keys,Finset.mem_filter,indices,mem_Ico,chosenEq hn,and_assoc]

theorem freqRange (hi : i < slots N) : 1 ≤ freq N i ∧ freq N i < 2*N.sqrt := by
  have := (Nat.div_lt_iff_lt_mul (stridePos N)).mpr hi
  refine ⟨Nat.succ_pos _,?_⟩
  have hz : 0 ≤ i / stride N := Nat.zero_le _
  unfold freq
  omega

theorem decoded (hn : 2 ≤ N) (hi : i < slots N) (ha : alive N i) :
    freq N i ∈ Safe.keys N (point N i) ∧ code N (point N i) (freq N i) = i := by
  obtain ⟨hl,hu⟩ := freqRange hi
  obtain ⟨ht,hc⟩ := (Sweep.inArc hn hl (s := point N i) (q := lap N i)).mp
    ⟨Nat.le_add_right _ _,ha.2⟩
  refine ⟨(memKey hn).mpr ⟨hl,hu,hc⟩,?_⟩
  rw [code,ht,← show base N i = Sweep.firstAt N (freq N i,lap N i) from rfl,point,
    Nat.add_sub_cancel_left,lap,Nat.div_add_mod,freq,Nat.add_sub_cancel,Nat.div_add_mod]

theorem packedLt {b r t y : ℕ} (ht : t < b) (hy : y < r) : b*y+t < r*b := by
  calc
    _ < b*y+b := Nat.add_lt_add_left ht _
    _ = (y+1)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hy

theorem encoded (hn : 2 ≤ N) (hs : u < grid N) (hj : j ∈ Safe.keys N u) :
    code N u j < slots N ∧ freq N (code N u j) = j ∧ point N (code N u j) = u ∧
      alive N (code N u j) := by
  obtain ⟨hl,hu,hc⟩ := (memKey hn).mp hj
  obtain ⟨ha,hb⟩ := (Sweep.inArc hn hl).mpr ⟨rfl,hc⟩
  have ht := arcBound hl hb
  have hp := (packedLt ht (Nat.lt_succ_of_le (Sweep.turnBound hs (j := j)))).trans_le
    (spanBound hl hu)
  have he : freq N (code N u j) = j := by
    rw [freq,code,Nat.mul_add_div (stridePos N),Nat.div_eq_of_lt hp]
    omega
  have hr : lap N (code N u j) = Sweep.turn N u j := by
    rw [lap,he,code,Nat.mul_add_mod,Nat.mod_eq_of_lt hp,Nat.mul_add_div (widthPos N j),
      Nat.div_eq_of_lt ht,Nat.add_zero]
  have hx : point N (code N u j) = u := by
    rw [point,base,hr,he,code,Nat.mul_add_mod,Nat.mod_eq_of_lt hp,Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht,Nat.add_sub_of_le ha]
  refine ⟨packedLt hp (by omega : j-1 < 2*N.sqrt-1),he,hx,?_⟩
  rw [alive,hx,hr,he]
  exact ⟨hs,hb⟩
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
