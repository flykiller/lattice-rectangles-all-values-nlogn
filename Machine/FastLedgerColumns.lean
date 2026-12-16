import FastLedgerSheetsValue
import FastHybrid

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

def head (N d : ℕ) (ord wt : Bool) := (Terms.shelf ord wt N d).head
def factor (N d : ℕ) (ord wt : Bool) (e : ℕ) (u : Poles.U d) :=
  (Sheets.prepared N d e ord wt).freeze (batchBits N) u

def calculate (N d : ℕ) (ord wt : Bool) (u : Poles.U d) :=
  Digits.add (head N d ord wt) (Digits.combine (Machine.factors d)
    (fun e ↦ factor N d ord wt e u))

def output (N d : ℕ) (ord wt : Bool) (u : Poles.U d) :=
  Machine.pick (Machine.plans (Machine.ops N) (Memo.build N) N ord wt) ⟨d,u⟩

def contribution (N d : ℕ) (ord wt : Bool) :=
  ((Machine.factors d).map (fun e ↦ (Sheets.prepared N d e ord wt).bound)).sum

def weight (N d : ℕ) (ord wt : Bool) :=
  (head N d ord wt).bound + contribution N d ord wt

theorem same (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) (u : Poles.U d') :
    output N d' ord wt u = calculate N d' ord wt u := by
  simp only [output,Machine.pick,Machine.plans,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (mem_Ico.mp hd).2,Option.getD_some,Machine.plan,dite_eq_left True.intro,
    Machine.combineMap,calculate,head,Terms.shelf]
  congr 1
  have he : (Machine.factors d').map (fun e ↦ (((Machine.ops N).getD e Machine.zeroOp).run
      (Terms.shelf ord wt N d') (Machine.coeffs N ord wt) d' (batchBits N)).freeze (batchBits N)) =
      (Machine.factors d').map (fun e ↦ factor N d' ord wt e) := by
    refine List.map_congr_left ?_
    intro e he
    rw [Machine.opsEq hd he]
    rfl
  have eq := congrArg (fun fs ↦ Digits.combine fs (fun f ↦ f u)) he
  simp only [Machine.combineMap,Terms.shelf,Array.getD_eq_getD_getElem?] at eq
  exact eq

theorem amount (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) (u : Poles.U d') :
    (output N d' ord wt u).bound = weight N d' ord wt := by
  rw [same hd]
  rfl

theorem cap (hd : d' ∈ Ico 1 (4*N.sqrt)) (ord wt : Bool) :
    Cap (weight N d' ord wt) (11*(precision N+3)+3) := by
  have h : (⟨d',1⟩ : Spread.Source) ∈ Spread.sources N :=
    mem_sigma.mpr ⟨hd,memUnits (mem_Ico.mp hd).1 _⟩
  have ht := (Machine.plansRead ord wt h).1
  rw [← amount hd ord wt 1]
  exact ht.symm ▸ Machine.scheduleCap hd ord wt (batchBits N) 1

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
