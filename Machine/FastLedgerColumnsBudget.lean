import FastLedgerColumnsLine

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

def count (N : ℕ) := 4*N.sqrt-1
def series (ord : Bool) (N : ℕ) :=
  Array.ofFn fun i : Fin (count N) ↦ block N (1+i.val) ord
def archive (ord : Bool) := (tape.array (block 1 1 ord)).via (series ord)
def effort (N : ℕ) := Ledger.amount (count N) (fun i ↦ time N (1+i))

theorem measured (ord : Bool) : Measured (archive ord) := Measured.via (Measured.array measureTape _) _

theorem space (ord : Bool) : Tapes.LinearSpace (archive ord) := by
  refine ⟨577,?_⟩
  intro N hn
  change (tape.arrayWords (Array.ofFn fun i : Fin (count N) ↦ block N (1+i.val) ord)).length ≤ _
  rw [Ledger.tabLength tape _ (fun i ↦ width (1+i)) (fun _ ↦ blockWords ..)]
  have he : ∑ i ∈ range (count N), width (1+i) ≤ ∑ _ ∈ range (count N), (31*(4*N.sqrt)+19) := by
    refine sum_le_sum ?_
    intro i hi
    have := mem_range.mp hi
    have := Nat.totient_le (1+i)
    unfold count at *
    rw [width]
    omega
  rw [sum_const,card_range,smul_eq_mul] at he
  have hh : count N ≤ 4*N.sqrt := Nat.sub_le _ _
  have hx := he.trans (Nat.mul_le_mul_right _ hh)
  nlinarith only [hn,hx,hh,cutSquare N,Nat.sqrt_le_self N]

theorem units (hd : 0 < d') : (Poles.units d').card = d'.totient := by
  let : NeZero d' := ⟨hd.ne'⟩
  rw [Poles.units,dite_eq_left hd,card_univ,ZMod.card_units_eq_totient]

theorem perRow (hd : d' ∈ Ico 1 (4*N.sqrt)) :
    time N d'+3 ≤ (precision N+55)*(4*N.sqrt)+44+
      12*((Poles.units d').card*(divisors d').card) := by
  obtain ⟨hp,hl⟩ := mem_Ico.mp hd
  rw [time,fee,cost,← FactorsList.card hp,units hp]
  have hc : FactorsList.count d' ≤ d'+1 := FactorsList.limit ..
  have hh := Nat.totient_le d'
  nlinarith only [hh,hc,hl,Nat.mul_le_mul_left (precision N) (hh.trans hl.le)]

theorem budget (hn : 2^32 ≤ N) : effort N ≤ 1841*(N*precision N) := by
  let z := (precision N+55)*(4*N.sqrt)+44
  have he : ∑ d ∈ Ico 1 (4*N.sqrt), (time N d+3) ≤ ∑ d ∈ Ico 1 (4*N.sqrt),
      (z+12*((Poles.units d).card*(divisors d).card)) :=
    sum_le_sum fun _ h ↦ perRow h
  conv_rhs at he => rw [sum_add_distrib,sum_const,Nat.card_Ico,smul_eq_mul,← mul_sum,
    ← Poles.distribution]
  change (∑ i ∈ range (4*N.sqrt-1), (time N (1+i)+3))+1 ≤ _
  rw [← sum_Ico_eq_sum_range (fun d ↦ time N d+3)]
  have hx := he.trans (Nat.add_le_add (Nat.mul_le_mul_right z (Nat.sub_le _ _))
    (Nat.mul_le_mul_left 12 (scatter hn)))
  unfold z at hx
  have hp := Nat.le_mul_of_pos_right N (precisionPos N)
  nlinarith only [hn,hx,hp,Nat.sqrt_le_self N,Nat.mul_le_mul_left (precision N+55) (cutSquare N)]

end Columns
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
