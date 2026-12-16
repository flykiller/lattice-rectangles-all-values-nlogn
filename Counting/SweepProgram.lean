import SweepScan

namespace Rectangles.Analysis.Digits.Sweep
open Line Spread Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- Generate both lists using the sparse program. Only the sweep generates samples.
def input (N : ℕ) : Input :=
  let m := (pairs (2*N.sqrt-1)).length
  let ds := (List.range (4*N.sqrt)).filter (fun d => 1 ≤ d)
  ⟨ds.flatMap (Sparse.row N m false),ds.flatMap (Sparse.row N m true),(result N).data⟩

def run (N : ℕ) : Array ℤ :=
  if 2 ≤ N then (execute N (input N)).counts.data else Array.replicate N 0

def indexWork (N : ℕ) :=
  (events N).length + 2*grid N + (result N).visits

-- Grid buckets, one output array, event list and bucket contents, and
-- working lists at the current position. Excludes arithmetic in queryCode.
def indexCells (N : ℕ) :=
  2*grid N + 2*(events N).length + 4*(result N).peak

theorem agrees (N : ℕ) : run N = Sparse.run N := by
  by_cases hn : 2 ≤ N
  · have hi : input N = Sparse.input N := by simp only [input,dataEq hn,Sparse.input]
    rw [run,hi,Sparse.run]
  · simp only [run,Sparse.run,ite_eq_right hn]

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  rw [agrees]
  exact Sparse.correct N

theorem bounds {N : ℕ} (hn : 2 ≤ N) :
    indexWork N ≤ 81936*N*(precision N+1) ∧ indexCells N ≤ 40*N := by
  obtain ⟨hv,hp⟩ := visitBound hn
  have he := eventCount N
  have hg := (gridBounds N hn).2.1
  have hr : reach N ≤ 16*(128+2*precision N) := by unfold reach spanP; omega
  have hx := Nat.mul_le_mul_left (40*N) hr
  have hk := Nat.sqrt_le_self N
  unfold indexWork indexCells
  constructor
  · nlinarith only [he,hg,hv,hx,Nat.zero_le (N*precision N)]
  · omega

theorem certified {N : ℕ} (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    (Sparse.indexChecks N : ℝ) ≤ 256*N*Real.log N ∧
    Sparse.terms N ≤ 256*N*N.sqrt ∧
    indexWork N + downstreamWork N ≤ 89398*N*(precision N+1) ∧
    indexCells N + downstreamCells N ≤ 324*N+130 := by
  obtain ⟨_,_,hi,ht,_,hw,hc⟩ := Sparse.result hn
  obtain ⟨ha,hb⟩ := bounds hn
  refine ⟨(correct N).1,(correct N).2,hi,ht,?_,by omega⟩
  exact (Nat.add_le_add ha hw).trans_eq (by ring)

end Rectangles.Analysis.Digits.Sweep
