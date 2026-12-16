import FastLedgerTermsRound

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
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}
namespace Scan
variable {d'' : ℕ} {p' : Pair}

def entry (N d : ℕ) (ord wt : Bool) :=
  (count N d,output false ord wt N d,output true ord wt N d)

def entryCode := Codec.unsigned.pair (Bins.triplet.pair Bins.triplet)

def cost (N d : ℕ) :=
  let t := Bins.fee (d+1) (size N d)
  2*size N d+3+(t+t+1)+1

theorem measure : Measured entryCode :=
  Measured.pair (Measured.pair Bins.measureThree _) _

theorem length (N d : ℕ) (ord wt : Bool) :
    (entryCode.pack (entry N d ord wt)).length = 12*d+37 := by
  simp only [entryCode,entry,output,Codec.pairLength,Bins.width]
  rw [FixedWidth.unsigned]
  omega

theorem costEq (N d : ℕ) : cost N d = 20*size N d+24*d+57 := by
  simp only [cost,Bins.fee,Bins.cost,Group.Patch.fee]
  omega

theorem build (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive)
    (hd : Num W.env D) (ord wt : Bool) :
    Issued W (fun x ↦ entryCode.pack (entry (W.N x) (D x) ord wt)) (fun x ↦ cost (W.N x) (D x)) := by
  let t := fun x ↦ Bins.fee (D x+1) (size (W.N x) (D x))
  refine Issued.next (F:=Codec.unsigned) (f:=fun x ↦ count (W.N x) (D x))
    (ys:=fun x ↦ (Bins.triplet.pair Bins.triplet).pack
      (output false ord wt (W.N x) (D x),output true ord wt (W.N x) (D x)))
    (r:=fun x ↦ t x+t x+1) (tally h hd) FixedWidth.unsigned.measured ?_
  intro β U q v c
  have hc : Num U.env (fun y ↦ count (U.N y) (D (q y))) :=
    (c.eq (fun y ↦ by rw [v.size])).view
  have ha := issue (h.extend v) (g.extend v) (v.number hd) hc false ord wt
  have hb := issue (h.extend v) (g.extend v) (v.number hd) hc true ord wt
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at ha hb
  exact Issued.pair Bins.measureThree ha hb

def rows (ord wt : Bool) (N : ℕ) :=
  Array.ofFn fun i : Fin (4*N.sqrt) ↦ entry N i.val ord wt
def archive (ord wt : Bool) := (entryCode.array (entry 0 0 ord wt)).via (rows ord wt)

theorem measured (ord wt : Bool) : Measured (archive ord wt) :=
  Measured.via (Measured.array measure _) _

theorem generate (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive) (ord wt : Bool) :
    Issued W (fun x ↦ (archive ord wt).pack (W.N x))
      (fun x ↦ Ledger.amount (4*(W.N x).sqrt) (cost (W.N x))) := by
  refine Issued.varTab (E:=entryCode) (C':=fun x ↦ cost (W.N x))
    (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ entry (W.N x) i.val ord wt)
    measure ((Num.const 4).mul h.root) ?_
  intro β U q i v hi _
  have gr := build (h.extend v) (g.extend v) hi ord wt
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
