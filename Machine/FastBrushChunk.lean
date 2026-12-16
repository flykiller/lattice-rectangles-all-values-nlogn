import FastCanopyComplete
import FastExactScatter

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
namespace Chunk
variable {d' r b u : ℕ}

def length (N : ℕ) := N / precision N + 1
def rounds (N : ℕ) := 16 * precision N
def total (N : ℕ) := rounds N * length N
def ways (N : ℕ) := 4*N.sqrt-1
def degree (N i : ℕ) := i % ways N + 1
def rank (N i : ℕ) := i / ways N
def index (N d r : ℕ) := ways N*r+(d-1)
def live (N i : ℕ) := rank N i < (degree N i).totient
def source (N i : ℕ) : Source :=
  ⟨degree N i,Columns.unitAt (degree N i) (rank N i)⟩
def nodeCount (N : ℕ) := 2*TwoPass.widthZ N
def shift (N i : ℕ) : ℤ := (i:ℤ)+1-TwoPass.widthZ N
def entries (N : ℕ) := length N * nodeCount N

instance (N i : ℕ) : Decidable (live N i) := by unfold live;infer_instance

theorem size (hn : 2 ≤ N) : length N * precision N ≤ 2*N := by
  rw [length,Nat.succ_mul]
  have := Nat.div_mul_le_self N (precision N)
  have := Seeds.precisionSmall hn
  omega

theorem enough (N : ℕ) : 16*N ≤ total N := by
  rw [total,rounds,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 16 (Nat.lt_mul_div_succ N (precisionPos N)).le

theorem small (hn : 2 ≤ N) : length N ≤ 2*N :=
  (Nat.le_mul_of_pos_right _ (precisionPos N)).trans (size hn)

theorem nodesPos (N : ℕ) : 0 < nodeCount N := by rw [nodeCount,widthEq,wideWidth];omega

theorem nodesBound (hn : 2 ≤ N) : nodeCount N ≤ 42*precision N := by
  have := (Spread.widthBounds hn).2
  have := precisionPos N
  rw [nodeCount,widthEq,wideWidth]
  omega

theorem entriesBound (hn : 2 ≤ N) : entries N ≤ 84*N := by
  calc
    _ ≤ length N * (42*precision N) := Nat.mul_le_mul_left _ (nodesBound hn)
    _ = 42*(length N*precision N) := by ring
    _ ≤ _ := by have := size hn;omega

theorem waysPos (hn : 2 ≤ N) : 0 < ways N := by
  have := Nat.sqrt_pos.mpr (by omega : 0 < N)
  unfold ways
  omega

theorem valid (hn : 2 ≤ N) (i : ℕ) : degree N i ∈ Ico 1 (4*N.sqrt) := by
  have := Nat.mod_lt i (waysPos hn)
  rw [degree,mem_Ico]
  unfold ways at *
  omega

theorem inside (hd : d' ∈ Ico 1 (4*N.sqrt)) (hr : r < d'.totient) :
    index N d' r < total N := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hd
  have := Nat.totient_le d'
  calc
    _ < (4*N.sqrt)*ways N := Canopy.packedLt (by unfold ways;omega) (by omega)
    _ ≤ (4*N.sqrt)*(4*N.sqrt) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 16*(N.sqrt*N.sqrt) := by ring
    _ ≤ 16*N := Nat.mul_le_mul_left _ (Nat.sqrt_le N)
    _ ≤ _ := enough N

theorem coords (hd : d' ∈ Ico 1 (4*N.sqrt)) (r : ℕ) :
    degree N (index N d' r) = d' ∧ rank N (index N d' r) = r := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hd
  have hl : d'-1 < ways N := by unfold ways;omega
  simp only [degree,rank,index,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,
    Nat.mul_add_div (by omega : 0 < ways N),Nat.div_eq_of_lt hl]
  omega

theorem undo (N i : ℕ) : index N (degree N i) (rank N i) = i := by
  rw [index,degree,rank,Nat.add_sub_cancel,Nat.div_add_mod]

end Chunk
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
