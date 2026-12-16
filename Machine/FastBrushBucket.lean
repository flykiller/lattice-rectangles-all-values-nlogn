import FastBrushPairs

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

def gcds (N : ℕ) := Array.ofFn fun i : Fin (count N) ↦ bucket N i.val
def gcdTape := (Codec.unsigned.array 0).via gcds

theorem countNum (h : Cook.Inputs W) : Num W.env (fun x ↦ count (W.N x)) :=
  (sizeNum h).mul (sizeNum h)

theorem measureGcd : Measured gcdTape :=
  Measured.via (Measured.array FixedWidth.unsigned.measured 0) gcds

theorem spaceGcd : Tapes.LinearSpace gcdTape := by
  refine ⟨9,fun N hn ↦ ?_⟩
  change (Codec.unsigned.arrayWords (gcds N)).length ≤ _
  rw [FixedWidth.unsigned.length,gcds,Array.size_ofFn]
  have := countBound N
  omega

theorem timeGcd (hn : 2^32 ≤ N) :
    (2*(precision N+1)+3+3)*count N+1 ≤ 41*(N*precision N) := by
  have hh := Nat.le_mul_of_pos_right N (precisionPos N)
  have he := Nat.mul_le_mul_right (precision N) (countBound N)
  rw [Nat.mul_assoc] at he
  have hl := countBound N
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul,one_mul,mul_comm (precision N)]
  omega

theorem totalGcd (h : Cook.Inputs W) : Issued.Total W gcdTape := by
  refine Issued.total (Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (i : Fin (count (W.N x))) ↦ bucket (W.N x) i.val)
    (t:=fun x ↦ 2*(precision (W.N x)+1)+3)
    FixedWidth.unsigned.measured (countNum h) ?_) 41 (fun x hx ↦ timeGcd hx)
  intro β U q i v hi hl
  have hs := v.number (sizeNum h)
  have ha := hi.div hs
  have hb := hi.mod hs
  refine Euclid.issue ha (ha.add hb) (v.number (h.digits.add (Num.const 1))) ?_
  intro y
  have hh := lt_of_lt_of_le (limits (h.large _) (hl y)).1 (sideBound _)
  rw [pow_succ']
  exact lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (precisionBound _))

theorem fetch (u : Tapes.Present W gcdTape) (hi : Num W.env I)
    (hl : ∀ x, I x < count (W.N x)) :
    Num W.env (fun x ↦ bucket (W.N x) (I x)) := by
  have hv : Codec.unsigned.ArrayView W (fun x ↦ gcds (W.N x)) := u.view
  have hu : Num W.env (fun x ↦ (gcds (W.N x)).getD (I x) 0) := hv.getD hi 0
  refine hu.eq ?_
  intro x
  simp only [gcds,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (hl x),
    Option.getD_some]

end Third
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
