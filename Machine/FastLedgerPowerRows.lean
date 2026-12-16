import FastLedgerPowerNum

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

def back (k : ℕ) := Patch.row (sizeAt k) (baseAt k)
def straight (k : ℕ) := Patch.result (primary k) (sizeAt k) (baseAt k)
def index (k i : ℕ) := Patch.reverse (sizeAt k) (baseAt k) (sizeAt k) i
def pair (k : ℕ) := (back k, straight k)
def rowCode := Patch.code.pair Patch.output
def rowCost (P k : ℕ) := (P+3)*sizeAt k+1+Patch.cost (primary k) (sizeAt k)+1

theorem measure : Measured rowCode := Measured.pair Patch.measured _

theorem rowLength (k : ℕ) : (rowCode.pack (pair k)).length =
    2*sizeAt k+2*primary k+5 := by
  rw [rowCode,pair,Codec.pairLength]
  simp only [back,straight,Patch.len,Patch.length]
  omega

theorem write (h : Primes W b) (hb : ∀ x, 2 < b x) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ Patch.code.pack (back (p x)))
      (fun x ↦ (precision (W.N x)+3)*sizeAt (p x)+1) := by
  refine Issued.tabulate (E:=Codec.unsigned)
    (f:=fun x (i : Fin (sizeAt (p x))) ↦ baseAt (p x) i.val) (t:=fun x ↦ precision (W.N x))
    FixedWidth.unsigned.measured (sizeNum h.toInfo hp hl) ?_
  intro β U q i v hi _
  have g := h.extend v
  have ht := g.power (v.number hp) (fun y ↦ hl (q y))
  have hs := field g (g.leastAt (v.number hp) (fun y ↦ hl (q y)))
    (fun y ↦ primeBound (hb _) (hl _)) (fun _ ↦ leastPrime _) ht (fun _ ↦ primaryPos _) hi
  refine ⟨(Values.single hs.val).writer.emit.bound (fun y _ ↦ by rw [v.size]),?_⟩
  exact smallNatWord ht (fun _ ↦ (localBound _ _ _ (primaryPos _)).le)

theorem writePair (h : Primes W b) (hb : ∀ x, 2 < b x) (hp : Num W.env p) (hl : ∀ x, p x < b x) :
    Issued W (fun x ↦ rowCode.pack (pair (p x)))
      (fun x ↦ rowCost (precision (W.N x)) (p x)) := by
  refine Issued.next (F:=Patch.code) (f:=fun x ↦ back (p x))
    (ys:=fun x ↦ Patch.output.pack (straight (p x)))
    (r:=fun x ↦ Patch.cost (primary (p x)) (sizeAt (p x))) (write h hb hp hl) Patch.measure ?_
  intro β U q v a
  refine Patch.generate (a':=fun y ↦ baseAt (p (q y))) (v.number (h.power hp hl))
    (v.number (sizeNum h.toInfo hp hl)) ?_ (fun _ _ _ ↦ localBound _ _ _ (primaryPos _))
  intro γ T r i w hi he
  exact (tabGet (E:=Codec.unsigned) (deflt:=0)
    (f:=fun z (j : Fin (sizeAt (p (q (r z))))) ↦ baseAt (p (q (r z))) j.val)
    (a.extend w) (fun z ↦ ⟨i z,he z⟩) hi).view

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
