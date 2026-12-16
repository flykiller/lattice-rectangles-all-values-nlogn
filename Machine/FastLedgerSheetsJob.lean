import FastLedgerSheets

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
namespace Sheets
open Strand
variable {I J D E R : α → ℕ} {a' b' d' e' r l : ℕ} {ord wt : Bool}
open Machine.Mixed

def left (N d : ℕ) (ord wt : Bool) {e : ℕ} (u : Poles.U e) :=
  Machine.atKey (Terms.shelf ord wt N d) (liftIndex d u⁻¹)

def right (N : ℕ) (ord wt : Bool) {e : ℕ} (u : Poles.U e) :=
  Machine.kernel (Machine.coeffs N ord wt) u

def job (N d : ℕ) (hp : 0 < e') (ord wt : Bool) :=
  let a := fun i : Poles.U e' ↦ left N d ord wt i
  let c := fun i : Poles.U e' ↦ right N ord wt i
  Convolve.group hp (Tensor.total a) (Tensor.total c) (batchBits N) a c

theorem enough (hd : d' ∈ Ico 1 (4*N.sqrt)) (he : e' ∈ divisors d') (hp : 0 < e')
    (ord wt : Bool) : (job N d' hp ord wt).work + 2 ≤ Machine.magnitude N := by
  have hh := Machine.inputReserve hd he ord wt
  simp only [Machine.inputNeed,Machine.uniformMethod,dite_eq_left hp] at hh
  exact hh

theorem sound (hn : 2^32 ≤ N) (hd : d' ∈ Ico 1 (4*N.sqrt)) (he : e' ∈ divisors d')
    (hp : 0 < e') (ord wt : Bool) : Convolve.Sound (job N d' hp ord wt) := by
  have h := Machine.shelfGood (by omega : 2 ≤ N) hd ord wt
  have hl := (block he).2.trans_lt (mem_Ico.mp hd).2
  apply Convolve.groupSound
  · intro u
    exact ⟨_,h.values _ (mem_Ico.mp (liftFacts he u⁻¹).1).2⟩
  · intro u
    exact ⟨_,Machine.kernelGood ord wt (mem_filter.mp he).2 hl u⟩

theorem sumAll (hk : 0 < k) (f : Poles.U k → Digits.Code) :
    (∑ i ∈ range (Machine.Mixed.radix hk).shape.size, (f (Machine.Mixed.read (Machine.Mixed.tables hk) i)).bound) =
      Tensor.total f := by
  let : NeZero k := ⟨hk.ne'⟩
  rw [Tensor.total,← List.sum_toFinset _ (unitNodup _),Machine.unitsEq hk,Poles.units,dite_eq_left hk,
    ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (Equiv.sum_comp (Machine.Mixed.radix hk).code.symm (fun u ↦ (f u).bound))
  exact sum_congr rfl fun i _ ↦ by rw [Machine.Mixed.tables,Machine.Mixed.readEq]

theorem totals (N d : ℕ) (hp : 0 < e') (ord wt : Bool) :
    let j := job N d hp ord wt
    (∑ i ∈ range j.shape.size, (j.first i).bound) = j.a ∧
    (∑ i ∈ range j.shape.size, (j.second i).bound) = j.b :=
  ⟨sumAll hp (left N d ord wt),sumAll hp (right N ord wt)⟩

theorem ceiling (hd : d' ∈ Ico 1 (4*N.sqrt)) (he : e' ∈ divisors d')
    (hp : 0 < e') (ord wt : Bool) :
    let j := job N d' hp ord wt
    j.a ≤ 2^(6*(precision N+3)) ∧ j.b ≤ 2^(6*(precision N+3)) := by
  obtain ⟨_,ha,hb⟩ := dataBounds hd he ord wt
  exact ⟨ha,hb.enlarge (by omega)⟩

end Sheets
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
