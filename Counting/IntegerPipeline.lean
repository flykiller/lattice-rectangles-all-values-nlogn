import IntegerStorage
noncomputable section
namespace Rectangles.Analysis.Line.ZTransform
open Fixed Far Safe Final Geometry
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N : ℕ} {u : Data}

-- Count both geometric progressions, the transform, the final combinations,
-- the sieve and the streaming moment scan. The data are supplied separately.
def work (N : ℕ) (u : Data) :=
  grid (capacity N) + (N+1) + jobs N (solve N u)

-- Logical cells, with one pair of signed components per complex entry.
-- The two input arrays are shared by expand and the transform.
def storage (N : ℕ) (u : Data) :=
  let m := capacity N
  let t := prepared N m u
  let f := coefficients N m t
  2+u.samples.size+u.main.size+t.twiddle.size+t.scale.size+(solve N u).peak+
    (N+1)+FastSieve.cells N f

def safeTables (N : ℕ) (u : Data) :=
  let m := capacity N
  let t := prepared N m u
  let B := workBits m
  let d := Safe.levels m
  let R := width m
  powersFit N m u ∧ treeFits R B (grid m) t.twiddle t.samples d 0 1 ∧
  (∀ i < grid m, fits R (load t.twiddle i)) ∧
  (∀ i < grid m, fits R (load t.samples i)) ∧
  ∀ i, 0 < i → i ≤ N → fits R (load t.scale i) ∧ fits R (load t.main i) ∧
    fits (2*R+4) (combine (2^B) t (transform (2^B) d t) i)

theorem widthLinear {M : ℕ} (hm : 2 ≤ M) :
    width M ≤ 24*precision M+420 := by
  have := bitsLinear hm
  have := placesBound hm
  have := levelsBound M
  unfold width high extra
  omega

def contract (N : ℕ) (u : Data) :=
  let m := capacity N
  let a := (solve N u).counts.data
  let f := coefficients N m (prepared N m u)
  a.size = N ∧
  (∀ i < N, a.getD i 0 = ((rectangles (i+1)).card : ℤ)) ∧
  work N u ≤ 74*N*(precision N+1) ∧
  storage N u ≤ 40*N+9 ∧
  width m ≤ 54*precision N+606 ∧
  safeTables N u ∧ FastSieve.exactInput N f ∧ FastSieve.certified N f

theorem pipeline (hn : 2 ≤ N) (h : ready N (capacity N) u)
    (hx : u.samples.size = grid (capacity N)) (hy : u.main.size = N+1) :
    contract N u := by
  let m := capacity N
  have hm := (capacityBounds N).1
  have hM := hn.trans hm
  have ht := generate hM hm h
  obtain ⟨eq,hf,hc,_,_,hp⟩ := verify hn ht
  have hg : grid m ≤ 8*N := by
    have := (gridBounds _ hM).2.1
    have := capacityBounds N
    unfold m; omega
  have ho : (solve N u).counts = FastSieve.recover N (coefficients N m (prepared N m u)) :=
    (congrArg Output.counts (solveEq N u)).trans eq
  refine ⟨?_,?_,?_,?_,?_,?_,hf,hc⟩
  · rw [ho]; exact hc.1
  · rw [ho]; exact hc.2.1
  · rw [work,solveEq]
    have hj := jobBound hn ht
    unfold m at hg
    nlinarith only [hj,hg,hn,Nat.zero_le (N*precision N)]
  · have hs := hc.2.2.2.1
    simp only [storage,hx,hy,(powersSize _ _ _).1,(powersSize _ _ _).2,solveEq]
    unfold m at hg
    omega
  · have he := widthLinear hM
    have := capacityPrecision N
    omega
  · obtain ⟨a,b,c⟩ := treeSafe hM ht
    exact ⟨progressionsSafe hM hm h,a,b,c,fun _ hi hu => readoutSafe hM ht hm hi hu⟩

theorem concrete (hn : 2 ≤ N) : contract N (input N) :=
  pipeline hn (inputOK hn) Array.size_ofFn Array.size_ofFn

theorem fullArray (hn : 2^32 ≤ N) :
    let m := capacity N
    contract N (input N) ∧
    tableCharge N ≤ 4*tabConstant*N*(precision N+1) ∧
    readerJobs (Fixed.reader m) m ≤ 18944000*m ∧
    rowStorage m ∧ boxStorage m ∧
    ∀ k w p d j i, d < Nodal.orders → i ≤ leafM m →
      fits (signedBits m) ((integerColumn m k w p d j).out.getD i 0) := by
  obtain ⟨_,_,a,_,_,b,c,d,_,_,_,e⟩ := Final.result hn
  exact ⟨concrete (by omega),a,b,c,d,e⟩

end Rectangles.Analysis.Line.ZTransform
