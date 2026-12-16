import FastLedgerFactorsRank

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
namespace FactorsList
open Ledger.Group
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}

def inverse (d : ℕ) := Patch.result (d+2) (d+1) (address d)
def entry (d : ℕ) := (table d,inverse d)
def code := Patch.code.pair Patch.output

theorem measure : Measured code := Measured.pair Patch.measured _

theorem length (d : ℕ) : (code.pack (entry d)).length = 4*d+13 := by
  rw [code,entry,Codec.pairLength,table,Patch.len,inverse,Patch.length]
  omega

theorem invert (hd : Num W.env D) (g : Packed W Patch.code (fun x ↦ table (D x))) :
    Issued W (fun x ↦ Patch.output.pack (inverse (D x)))
      (fun x ↦ Patch.cost (D x+2) (D x+1)) := by
  apply Patch.generate (a':=fun x ↦ address (D x)) (hd.add (Num.const 2)) (hd.add (Num.const 1))
  · intro β U q i v hi hl
    have hh := v.number hd
    have hr := lookup (g.extend v) hi (fun y ↦ by have := hl y;omega)
    exact Num.select (Sheets.mask hh hi).val hr (hh.add (Num.const 1))
  · intro x i hi
    have := limit (D x) i
    unfold address
    split <;> omega

theorem build (hd : Num W.env D) :
    Issued W (fun x ↦ code.pack (entry (D x))) (fun x ↦ 12*D x+27) := by
  have g := Issued.next (F:=Patch.code) (f:=fun x ↦ table (D x))
    (ys:=fun x ↦ Patch.output.pack (inverse (D x))) (r:=fun x ↦ Patch.cost (D x+2) (D x+1))
    (issue hd) Patch.measure (fun v ↦ invert (v.number hd))
  exact g.bound (fun _ _ ↦ by rw [Patch.cost,Patch.fee];omega)

theorem number (g : Packed W code (fun x ↦ entry (D x))) (hd : Num W.env D) :
    Num W.env (fun x ↦ count (D x)) :=
  lookup (D:=D) g.split.1 (hd.add (Num.const 1)) (fun _ ↦ by omega)

theorem access (g : Packed W code (fun x ↦ entry (D x))) (hi : Num W.env I)
    (hl : ∀ x, I x < count (D x)) : Num W.env (fun x ↦ element (D x) (I x)) := by
  have ht (x : α) : I x < D x+2 := (hl x).trans_le ((limit ..).trans (by omega))
  exact (Patch.lookup (p:=fun x ↦ D x+2) (n:=fun x ↦ D x+1) (a':=fun x ↦ address (D x))
    g.split.2 hi ht).eq (fun x ↦ atIndex (hl x))

end FactorsList
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
