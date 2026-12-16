import FastLedgerPrimary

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
namespace Factors

def powers (l : ℕ) := Array.ofFn fun i : Fin l ↦ primary i.val
def powerTable := (Codec.unsigned.array 0).via powers
def facts := basic.both powerTable

theorem measureFacts : Measured facts :=
  Measured.via (Measured.pair (Measured.via
    (Measured.array FixedWidth.unsigned.measured 0) powers) basic) _

theorem words (l : ℕ) : (facts.pack l).length = 4*l+3 := by
  change (World.join (basic.pack l) (Codec.unsigned.arrayWords (powers l))).length = _
  rw [World.join,List.length_cons,List.length_append,length,FixedWidth.unsigned.length,
    powers,Array.size_ofFn]
  omega

theorem powerWord (h : Num W.env n) (hp : Num W.env (fun x ↦ least (n x)))
    (hl : ∀ x, n x < p x) :
    Issued W (fun x ↦ Codec.unsigned.pack (primary (n x))) (fun x ↦ 2*p x+2) := by
  constructor
  · apply (powerLoop h hp).writer.emit.bound
    intro x _
    have := countBound (n x)
    have := hl x
    rw [OneLoop.time]
    omega
  · obtain ⟨d,hd⟩ := Strand.Estimate.size (h.add (Num.const 1))
    refine ⟨d,fun x hx ↦ Enclosed.single (z:=((primary (n x)):ℤ)) ?_ ?_⟩
    · rw [Int.natAbs_natCast]
      exact (primaryBound _).trans (hd _ hx)
    · exact Nat.one_le_pow _ _ (by decide)

theorem powerWrite (hn : Num W.env n) (h : Packed W basic n) :
    Issued W (fun x ↦ powerTable.pack (n x)) (fun x ↦ firstCost (n x)) := by
  refine Issued.tabulate (E:=Codec.unsigned) (f:=fun x (i : Fin (n x)) ↦ primary i.val)
    (t:=fun x ↦ 2*n x+2) FixedWidth.unsigned.measured hn ?_
  intro β U q i v hi hl
  exact powerWord hi (extract (h.extend v) hi hl) hl

theorem make (hn : Num W.env n) : Issued W (fun x ↦ facts.pack (n x))
    (fun x ↦ firstCost (n x)+firstCost (n x)+1) :=
  Issued.next (F:=basic) (f:=n) (ys:=fun x ↦ powerTable.pack (n x))
    (r:=fun x ↦ firstCost (n x)) (build hn) measure
    (fun v h ↦ powerWrite (v.number hn) h)

theorem both (h : Packed W facts n) : Packed W basic n ∧ Packed W powerTable n :=
  Packed.split (e:=basic) (d:=powerTable) (z:=fun x ↦ (n x,n x)) h

theorem primePower (h : Packed W facts n) (hi : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ primary (p x)) := by
  have v : Codec.unsigned.ArrayView W (fun x ↦ powers (n x)) := (both h).2.view
  have hu : Num W.env (fun x ↦ (powers (n x)).getD (p x) 0) := v.getD hi 0
  refine hu.eq ?_
  intro x
  simp only [powers,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (hl x),
    Option.getD_some]

theorem quotient (h : Packed W facts n) (hi : Num W.env p) (hl : ∀ x, p x < n x) :
    Num W.env (fun x ↦ rest (p x)) := hi.div (primePower h hi hl)

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
