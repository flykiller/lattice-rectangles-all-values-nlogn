import FastLedgerTermsRows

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

theorem space (ord wt : Bool) : Tapes.LinearSpace (archive ord wt) := by
  refine ⟨345,?_⟩
  intro N hn
  change (entryCode.arrayWords (Array.ofFn fun i : Fin (4*N.sqrt) ↦ entry N i.val ord wt)).length ≤ _
  rw [Ledger.tabLength entryCode _ (fun d ↦ 12*d+37) (fun _ ↦ length ..)]
  have he : ∑ d ∈ range (4*N.sqrt), (12*d+37) ≤ ∑ _ ∈ range (4*N.sqrt), (12*(4*N.sqrt)+37) :=
    sum_le_sum (fun _ hi ↦ by have := mem_range.mp hi;omega)
  rw [sum_const,card_range,smul_eq_mul] at he
  nlinarith only [hn,he,cutSquare N,Nat.sqrt_le_self N]

theorem time (hn : 2^32 ≤ N) : Ledger.amount (4*N.sqrt) (cost N) ≤ 1265*(N*precision N) := by
  have he : ∑ d ∈ range (4*N.sqrt), cost N d ≤
      ∑ d ∈ range (4*N.sqrt), (20*size N d + (24*(4*N.sqrt)+57)) := by
    refine sum_le_sum ?_
    intro d hd
    rw [costEq]
    have := mem_range.mp hd
    omega
  have hg : ∑ d ∈ range (4*N.sqrt), size N d = Sparse.visits N.sqrt := by
    simp only [Sparse.visits,Sparse.countKeys,size]
  rw [sum_add_distrib,← mul_sum,hg,sum_const,card_range,smul_eq_mul] at he
  rw [amountEq]
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [he,hn,visits hn,cutSquare N,Nat.sqrt_le_self N,hp]

theorem prepare (h : Cook.Inputs W) (g : Tapes.Present W Windows.archive) (ord wt : Bool) :
    Issued.Total W (archive ord wt) :=
  Issued.total (generate h g ord wt) 1265 (fun _ hn ↦ time hn)

theorem load (g : Tapes.Present W (archive ord wt))
    (hd : Num W.env D) (hl : ∀ x, D x < 4*(W.N x).sqrt) :
    Packed W entryCode (fun x ↦ entry (W.N x) (D x) ord wt) :=
  tabGet (E:=entryCode) (deflt:=entry 0 0 ord wt)
    (f:=fun x (i : Fin (4*(W.N x).sqrt)) ↦ entry (W.N x) i.val ord wt)
    g (fun x ↦ ⟨D x,hl x⟩) hd

theorem fetch (g : Packed W entryCode (fun x ↦ entry (W.N x) (D x) ord wt))
    (hk : Num W.env I) (hl : ∀ x, I x ≤ D x) (variableSide : Bool) :
    format.view W (fun x ↦ snapshot variableSide ord wt (W.N x) (D x) (I x)) := by
  obtain ⟨c,u⟩ := Packed.split g
  have hc : Num W.env (fun x ↦ count (W.N x) (D x)) := c.view
  have r : Packed W Bins.triplet (fun x ↦ output variableSide ord wt (W.N x) (D x)) := by
    cases variableSide
    · exact (Packed.split u).1
    · exact (Packed.split u).2
  obtain ⟨ha,hv⟩ := Bins.fetch (p:=fun x ↦ D x+1) (n:=fun x ↦ size (W.N x) (D x))
    (addr:=fun x ↦ address variableSide (W.N x) (D x))
    (stream:=fun x ↦ stream variableSide ord wt (W.N x) (D x)) r hk
    (fun x ↦ Nat.lt_succ_iff.mpr (hl x))
  exact ⟨ha,hv.shrink (UnitAt.guard hc).unit.val⟩

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
