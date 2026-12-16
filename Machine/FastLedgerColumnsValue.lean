import FastLedgerColumnsSum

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
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Columns
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}
variable {u : ∀ x, Poles.U (D x)}

def turn (N d : ℕ) (u : Poles.U d) := val u*((d-1)*((N+1)/2))

def join (N d : ℕ) (ord : Bool) (u : Poles.U d) :=
  let H := stage N d ord
  let G := inner N d ord
  let w := digit N d ord true u
  let z := times w (0, (2:ℤ)^(H+3+G))
  let v := ZTransform.shrink (2^(G+(H+3+G))) z
  ZTransform.shrink (2^3) (digit N d ord false u+v)

def value (N d : ℕ) (ord : Bool) (u : Poles.U d) :=
  let z := (Digits.phase d (turn N d u)).eval (stage N d ord)
  ZTransform.shrink (2^(outer N d ord+stage N d ord)) (times (join N d ord u) z)

theorem eq (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord : Bool) (u : Poles.U d') :
    value N d' ord u =
      (Machine.fastOrder (Machine.ops N) (Memo.build N) N ord).read ⟨d',u⟩ := by
  change _ = (Digits.mul (Digits.packed (output N d' ord false u) (output N d' ord true u))
      (Digits.phase d' (turn N d' u))).eval (Memo.floorBits N)
  simp only [Digits.mul,Digits.packed,Digits.add,Digits.imag,Digits.phase,amount hd]
  rfl

theorem Data.join (h : Data W D ord)
    (a : V W.env (fun x ↦ Columns.digit (W.N x) (D x) ord false (u x)))
    (b : V W.env (fun x ↦ Columns.digit (W.N x) (D x) ord true (u x))) :
    V W.env (fun x ↦ Columns.join (W.N x) (D x) ord (u x)) := by
  have hh := (h.requested true).unit
  have hv : V W.env (fun x ↦ (0,(2:ℤ)^Columns.requested (W.N x) (D x) ord true)) :=
    ⟨Z.const 0,hh.val⟩
  have r := (b.mul hv).shrink (h.inner.unit.add hh).val
  exact (a.add r).shrink (Z.const (2^3))

theorem Data.value (h : Data W D ord) (hu : Num W.env (fun x ↦ val (u x)))
    (a : V W.env (fun x ↦ Columns.digit (W.N x) (D x) ord false (u x)))
    (b : V W.env (fun x ↦ Columns.digit (W.N x) (D x) ord true (u x))) :
    V (SeriesWork.env W) (fun x ↦ Columns.value (W.N x) (D x) ord (u x)) := by
  have ht := hu.mul ((h.d.sub (Num.const 1)).mul
    ((h.left.input.add (Num.const 1)).div (Num.const 2)))
  have hp := SeriesWork.phase (number h.d) (number ht) h.pos
  have hz := hp.eval _ (scalar h.stage.unit.val)
  exact ((Estimate.slow (h.join a b)).mul hz).shrink (scalar (h.outer.unit.add h.stage.unit).val)

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
