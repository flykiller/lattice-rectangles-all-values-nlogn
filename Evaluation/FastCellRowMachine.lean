import FastCellFragment
import FastCellRow
import FastJobRange

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x u l i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.RowRead
open Line Line.Fixed Level RegularCount Online
variable {cell : Bool} {r : Row}

def run (cell : Bool) := Batch.fragment addr 68 (terms cell)
def base (cell : Bool) := Batch.scale 2 (terms cell) + 3

theorem jobEq (N x u l i j k : ℕ) (cell : Bool) :
    (if cell then inCell N x u else onGrid N x) (translate l (.many i j k)) =
    Job.row (row N x u l i j k cell) := by cases cell <;> rfl

theorem good (h : Bounds N x u l i j k) {S : Finset ℕ}
    (ht : captures S l (.many i j k)) (hs : ∀ a ∈ S, a ≤ N.sqrt) (cell : Bool) :
    GoodRow N (row N x u l i j k cell) ∧ 0 < (row N x u l i j k cell).step := by
  constructor
  · cases cell with
    | false => exact captureRange ht hs (gridCap h.sample).1 (gridCap h.sample).2
    | true => exact captureRange ht hs (cellCap h.sample h.cap).1 (cellCap h.sample h.cap).2
  · exact Nat.sub_pos_of_lt (Nat.add_lt_add_left h.lt l)

theorem load (h9 : M 9 = (x:Word w)) (h48 : M 48 = (denominator N:Word w))
    (h63 : M 63 = ((16*N.sqrt*u:ℕ):Word w)) (h64 : M 64 = (l:Word w))
    (h65 : M 65 = (i:Word w)) (h66 : M 66 = (j:Word w)) (h67 : M 67 = (k:Word w)) :
    Inputs addr (inputs N x u l i j k) 68 M := by
  intro t
  cases t <;> simp only [addr,inputs,Strip.cellCount,Int.cast_natCast,Int.cast_mul,
    Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,h9,h48,h63,h64,h65,h66,h67] <;> decide

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr (inputs N x u l i j k) 68 M)
    (hb : Bounds N x u l i j k) (hc : base cell ≤ c) :
    (run cell).Works a c m N s M (fun T ↦
      Batch.results T 68 (values (row N x u l i j k cell)) ∧
        Stable M T 68 (Batch.depth (terms cell))) := by
  have hm : 68+Batch.depth (terms cell) ≤ 2^32 := by cases cell <;> decide
  rw [← evaluated hb]
  exact Batch.works _ g h hi (valid hb cell) (bounded hb) (by decide) hm hc

theorem read (hw : 0 < w) (h : Batch.results M 68 (values r)) :
    (M 68).val = r.start ∧ (M 69).val = r.step ∧ (M 70).val = r.last ∧
      decode (M 71) = r.base ∧ decode (M 72) = r.delta := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  exact ⟨uintOfDecoded hw h0,uintOfDecoded hw h1,uintOfDecoded hw h2,h3,h4⟩

end Cells.RowRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
