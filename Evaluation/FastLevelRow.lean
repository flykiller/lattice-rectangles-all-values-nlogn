import FastRowCode
import FastCenterPacket
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

variable {m : ℕ}

noncomputable def standardRows (N m b : ℕ) : RowTables :=
  ⟨Series.model N 1,Series.model N 2,makePowers N Nodal.orders,Center.init N m b⟩

theorem getRowCost (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d : ℕ) (T : RowTables) :
    (getRow N x m r p d T).reads ≤ 34+(d+1)*2 := by
  exact Nat.add_le_add (Nat.le_refl 34) (powersCost T.powers r.last d)

theorem centerOpsEq (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d : ℕ) (T : RowTables) :
    (getRow N x m r p d T).data.centerOps = 61 := by
  simp only [getRow,Center.opsEq]
  decide

noncomputable def rowResult (N : ℕ) (s : ℝ) (r : Row) (w p : Bool) (b : ℕ) (v : RowData) :=
  let a := Nodal.α N s r
  let β := Nodal.β N s r
  let c := wt N p r.start
  let e := Line.slope N p r
  smooth w 0 * Series.value N 2 b β c e v.second +
    deriv (smooth w) 0 * Series.value N 1 b β c e v.first +
    polyResult N w a β c e v.powers

theorem termAccuracy (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (r : Row) (ha : 0 < r.start)
    (hs : 0 < r.step) (p : Bool) (hd : d = 1 ∨ d = 2) (b : ℕ) :
    let a := Nodal.α N ((x:ℝ)/m) r
    let β := Nodal.β N ((x:ℝ)/m) r
    let c := wt N p r.start
    let e := Line.slope N p r
    let out := Center.run (Center.prepare N m b) N x m r p d (Series.model N d)
    ‖Series.value N d b β c e out.data - Nodal.arrayLine N d a β c e r.last‖ ≤ stepSize b := by
  intro a β c e out
  let q := Series.request N x m r
  have hk : q.atTerm = Line.pick a β r.last := (Series.requestEq N x hm r hs).1
  have hz : Series.val q.offset = Line.shift a β q.atTerm := (Series.requestEq N x hm r hs).2.1
  have ht := Series.tailsEq N d x hm r hs (c+e*q.atTerm) e
  have he := Series.diff N d b r.last a β c e q (Center.nearestTerm (Center.prepare N m b) N x m r p d q.atTerm)
    hk hz ht.1 ht.2
  simp only [out,Center.run,Series.pairEq]
  rw [he]
  exact Center.nearestError hn x hm r ha p hd q.atTerm b

theorem rowAccuracy (hn : 2 ≤ N) (x : ℤ) (hm : 0 < m) (r : Row) (ha : 0 < r.start)
    (hs : 0 < r.step) (w p : Bool) (b : ℕ) :
    let out := getRow N x m r p Nodal.orders (standardRows N m b)
    ‖rowResult N ((x:ℝ)/m) r w p b out.data - Nodal.arrayRow N ((x:ℝ)/m) w p r‖ ≤
      24*stepSize b := by
  simp only [getRow,standardRows,Center.fetchEq,rowResult,polyResultEq,Nodal.arrayRow]
  exact Series.joinError w _ _ _ _ _ (termAccuracy hn x hm r ha hs p (d:=2) (Or.inr rfl) b)
    (termAccuracy hn x hm r ha hs p (d:=1) (Or.inl rfl) b)

end Rectangles.Analysis.Digits.Fast.Level
