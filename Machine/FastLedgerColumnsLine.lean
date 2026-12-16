import FastLedgerColumnsPoint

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

def unitAt (d i : ℕ) : Poles.U d :=
  if hd : 0 < d then Machine.Mixed.read (Machine.Mixed.tables hd) i else 1
def line (N d : ℕ) (ord : Bool) :=
  Array.ofFn fun i : Fin d.totient ↦ point N d ord (unitAt d i.val)
def lineCode := pointCode.array
  (((Bins.Sum.data 0 (fun _ ↦ 0),Bins.Sum.data 0 (fun _ ↦ 0))),0)
def block (N d : ℕ) (ord : Bool) := (entry N d ord,line N d ord)
def tape := code.pair lineCode
def time (N d : ℕ) := fee d+((cost N d+3)*d.totient+1)+1
def width (d : ℕ) := 4*d+27*d.totient+19

theorem measureLine : Measured lineCode := Measured.array measurePoint _
theorem measureTape : Measured tape := Measured.pair measureLine _

theorem lineWords (N d : ℕ) (ord : Bool) :
    (lineCode.pack (line N d ord)).length = 27*d.totient+1 := by
  change (pointCode.arrayWords _).length = _
  rw [line,Ledger.tabLength pointCode _ (fun _ ↦ 26) (fun _ ↦ words ..),
    sum_const,card_range,smul_eq_mul]
  omega

theorem blockWords (N d : ℕ) (ord : Bool) :
    (tape.pack (block N d ord)).length = width d := by
  rw [tape,block,Codec.pairLength,length,lineWords,width]
  omega

theorem Row.limit (h : Row W D ord) (x : α) : D x < Group.Factors.span (W.N x) :=
  Nat.lt_succ_of_lt (h.lt x)

theorem Row.units (h : Row W D ord) : Num W.env (fun x ↦ (D x).totient) :=
  (h.left.groups.units h.d h.limit h.pos).eq (fun x ↦ Machine.Mixed.sizeEq (h.pos x) _)

theorem Row.readUnit (h : Row W D ord) (hi : Num W.env I)
    (ht : ∀ x, I x < (D x).totient) :
    Num W.env (fun x ↦ val (unitAt (D x) (I x))) := by
  have hh (x : α) : I x < (Machine.Mixed.radix (h.pos x)).shape.size := by
    rw [Machine.Mixed.sizeEq (h.pos x)]
    exact ht x
  exact (h.left.groups.toUnit h.d h.limit h.pos hi hh).1.eq
    (fun x ↦ by rw [unitAt,dite_eq_left (h.pos x)])

theorem Data.line (h : Data W D ord) :
    Issued W (fun x ↦ lineCode.pack (Columns.line (W.N x) (D x) ord))
      (fun x ↦ (cost (W.N x) (D x)+3)*(D x).totient+1) := by
  refine Issued.tabulate (E:=pointCode)
    (f:=fun x (i : Fin (D x).totient) ↦ point (W.N x) (D x) ord (unitAt (D x) i.val))
    (t:=fun x ↦ cost (W.N x) (D x)) measurePoint h.units ?_
  intro β U q i v hi hl
  have ht := h.extend v
  have hg := ht.issue (u:=fun y ↦ unitAt (D (q y)) (i y)) (ht.readUnit hi hl)
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hg
  exact hg

theorem Row.build (h : Row W D ord) :
    Issued W (fun x ↦ tape.pack (block (W.N x) (D x) ord))
      (fun x ↦ time (W.N x) (D x)) := by
  refine Issued.next (F:=code) (f:=fun x ↦ entry (W.N x) (D x) ord)
    (ys:=fun x ↦ lineCode.pack (line (W.N x) (D x) ord))
    (r:=fun x ↦ (cost (W.N x) (D x)+3)*(D x).totient+1) h.initialize measure ?_
  intro β U q v g
  have hg := (load (h.extend v) (g.eq (fun y ↦ by rw [v.size]))).line
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hg
  exact hg

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
