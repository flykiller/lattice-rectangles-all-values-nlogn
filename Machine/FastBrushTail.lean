import FastBrushGcd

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
namespace Third
open Line.ZTransform (load)
variable {I J R : α → ℕ}

def side (N : ℕ) := 2*N.sqrt
def visits (N : ℕ) := side N * N.sqrt
def address (N i : ℕ) := i/N.sqrt
def addend (N i : ℕ) :=
  if address N i ≤ N.sqrt + (i%N.sqrt) then (weightData N).getD (i%N.sqrt) 0 else 0
def tailsAt (N : ℕ) := TwoPass.tails N.sqrt (weightData N)
def tail := Bins.output.via (fun N ↦ Bins.result (side N) (visits N) (address N) (addend N))
def cost (N : ℕ) := Bins.cost (side N) (visits N)

theorem rootPos (hn : 2^32 ≤ N) : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
theorem pos (hn : 2^32 ≤ N) : 0 < side N := Nat.mul_pos (by decide) (rootPos hn)

theorem visitBound (N : ℕ) : visits N ≤ 2*N := by
  rw [visits,side,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)

theorem sideBound (N : ℕ) : side N ≤ 2*N := Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)

theorem measure : Measured tail := Measured.via Bins.measureOutput _

theorem space : Tapes.LinearSpace tail := by
  refine ⟨7,fun N hn ↦ ?_⟩
  change (Bins.output.pack (Bins.result (side N) _ _ _)).length ≤ _
  rw [Bins.words]
  have := sideBound N
  omega

theorem sum (hn : 2^32 ≤ N) (hj : j < side N) :
    Bins.value (address N) (addend N) (visits N) j = (tailsAt N).getD j 0 := by
  let f := fun a b ↦ if a ≤ N.sqrt+b then (weightData N).getD b 0 else 0
  rw [Bins.value,visits,tailsAt,TwoPass.tailRead hj]
  change (∑ i ∈ range (side N*N.sqrt), if i/N.sqrt=j then f (i/N.sqrt) (i%N.sqrt) else 0) = _
  rw [Chunk.rectangular (side N) N.sqrt (rootPos hn) (fun a b ↦ if a=j then f a b else 0)]
  simp [sum_ite_irrel,hj,f]

theorem sizeNum (h : Cook.Inputs W) : Num W.env (fun x ↦ side (W.N x)) :=
  (Num.const 2).mul h.root

theorem scan (h : Cook.Inputs W) (u : Tapes.Present W Cook.group) :
    Bins.Inputs W (fun x ↦ side (W.N x)) (fun x ↦ visits (W.N x))
      (fun x ↦ address (W.N x)) (fun x ↦ addend (W.N x)) := by
  refine ⟨sizeNum h,(sizeNum h).mul h.root,fun x _ hl ↦
    (Nat.div_lt_iff_lt_mul (rootPos (h.large x))).mpr hl,?_⟩
  intro β U q i v hi _
  have hk := v.number h.root
  have ha := hi.div hk
  have hb := hi.mod hk
  have hw := Cook.groupValue (u.extend v) hb
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at hw
  exact ⟨ha,Z.select (Terms.Flag.le ha (hk.add hb)).val hw (Z.const 0)⟩

theorem total (h : Cook.Inputs W) (u : Tapes.Present W Cook.group) : Issued.Total W tail := by
  refine Issued.total (scan h u).run 18 ?_
  intro x hn
  have := sideBound (W.N x)
  have := visitBound (W.N x)
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  rw [Bins.cost,Ledger.Group.Patch.fee]
  omega

theorem read (h : Cook.Inputs W) (u : Tapes.Present W tail) (hi : Num W.env I)
    (hl : ∀ x, I x < side (W.N x)) :
    Z W.env (fun x ↦ (tailsAt (W.N x)).getD (I x) 0) :=
  (Bins.read (p:=fun x ↦ side (W.N x)) (n:=fun x ↦ visits (W.N x))
    (addr:=fun x ↦ address (W.N x)) (f:=fun x ↦ addend (W.N x)) u hi hl).eq
    (fun x ↦ sum (h.large x) (hl x))

end Third
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
