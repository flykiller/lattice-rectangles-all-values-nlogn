import FastJobInputs
import FastRowCode
import FastRegMoments

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online
variable {N s e L n : ℕ} {p : Bool} {T : RowTables}

-- Keep the actual data fetched for both poles, including the selected row.
def fromRow (N s n : ℕ) (p : Bool) (T : RowTables) : RowOutput → Prop
  | .empty => True
  | .one j => j ≤ N.sqrt
  | .row r v => GoodRow N r ∧ v = (getRow N s (denominator N) r p n T).data

theorem selectedRow {j : Level.Job} (hj : inRange N j) (s n : ℕ) (p : Bool) (T : RowTables) :
    fromRow N s n p T (execute N s n p T j).data := by
  cases j with
  | empty => trivial
  | one => exact hj
  | row => exact ⟨hj,rfl⟩

theorem selectedPowers (ht : T.powers = makePowers N n) {r : Row} {v : RowData}
    (hv : fromRow N s n p T (.row r v)) :
    GoodRow N r ∧ v.powers = (takePowers (makePowers N n) r.last n).data := by
  rw [fromRow] at hv
  obtain ⟨hr,rfl⟩ := hv
  refine ⟨hr,?_⟩
  change (takePowers T.powers r.last n).data = _
  rw [ht]

theorem selectedWidth (ht : T.powers = makePowers N n) {r : Row} {v : RowData}
    (hv : fromRow N s n p T (.row r v)) (hL : 0 < L) (hl : N.sqrt ≤ 2^L) (i : ℕ) :
    v.powers.getD i 0 ≤ 2^((n+2)*L) := by
  rw [(selectedPowers ht hv).2]
  exact moments hL hl r.last i

theorem selectedReads (N s n : ℕ) (p : Bool) (T : RowTables) (r : Row) :
    (execute N s n p T (.row r)).reads = 34 + 2*(n+1) := by
  change 34 + (takePowers T.powers r.last n).reads = _
  rw [momentReads]

def fromSide (N s n : ℕ) (p : Bool) (T : RowTables) : Option (Bundle × RowsOut) → Prop
  | none => True
  | some (_,v) => fromRow N s n p T v.high ∧ fromRow N s n p T v.mid ∧
      fromRow N s n p T v.low ∧ fromRow N s n p T v.tail

theorem servedRows {z : Option Bundle} (hz : orderedJobs N s e z) (n : ℕ) (p : Bool)
    (T : RowTables) : fromSide N s n p T (serve N s n e p T z).data := by
  cases z with
  | none => trivial
  | some z =>
    rw [orderedJobs] at hz
    obtain ⟨ha,hb,hc,hd⟩ := hz
    exact ⟨selectedRow ha s n p T,selectedRow hb s n p T,
      selectedRow hc s n p T,selectedRow hd s n p T⟩

theorem servedBoth {l r : ℕ} {x y : Option Bundle}
    (hx : orderedJobs N s r x) (hy : orderedJobs N s (l-1) y)
    (n : ℕ) (p : Bool) (T : RowTables) :
    fromSide N s n p T (serve N s n r p T x).data ∧
    fromSide N s n p T (serve N s n (l-1) p T y).data :=
  ⟨servedRows hx n p T,servedRows hy n p T⟩

theorem servedReads (N s n e : ℕ) (p : Bool) (T : RowTables) (z : Option Bundle) :
    (serve N s n e p T z).reads ≤ 4*(34+2*(n+1)) := by
  have H (j : Level.Job) : (execute N s n p T j).reads ≤ 34+2*(n+1) := by
    cases j with
    | empty | one => exact Nat.zero_le _
    | row r => exact (selectedReads N s n p T r).le
  cases z with
  | none => exact Nat.zero_le _
  | some z =>
    have ha := H (partJob N s (width N 4) z.high)
    have hb := H (partJob N s (width N 3) z.mid)
    have hc := H (partJob N s (width N 2) z.low)
    have hd := H (leafJob N s e z.tail)
    simp only [serve]
    omega

theorem servedReads128 (N s l r : ℕ) (p : Bool) (T : RowTables) (x y : Option Bundle) :
    (serve N s 128 r p T x).reads + (serve N s 128 (l-1) p T y).reads ≤ 2336 :=
  Nat.add_le_add (servedReads N s 128 r p T x) (servedReads N s 128 (l-1) p T y)

end Rectangles.Analysis.Digits.Fast.RegularCount
