import IntegerError

namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far Geometry Final
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- A closed integer program once the input tables and precision are supplied.
def program (N B d : ℕ) (u : Inputs) : Output :=
  if 2 ≤ N then run N B d u else ⟨⟨Array.replicate N 0,N⟩,0,0,0⟩

noncomputable section
variable {N M : ℕ} {u : Inputs}

def execute (N : ℕ) (u : Inputs) :=
  program N (workBits (capacity N)) (Safe.levels (capacity N)) u

def counts (N : ℕ) := (execute N (sources N)).counts.data

theorem verify (hN : 2 ≤ N) (h : admissible N (capacity N) u) :
    let M := capacity N
    let a := execute N u
    let f := coefficients N M u
    a.counts = FastSieve.recover N f ∧
    FastSieve.exactInput N f ∧ FastSieve.certified N f ∧
    a.loads = grid M ∧ a.outputs = Safe.levels M * grid M ∧ a.peak ≤ 2*grid M := by
  have hm := (capacityBounds N).1
  have hh := recoverInput (hN.trans hm) h hm
  have hc := charges (2^workBits (capacity N)) (grid (capacity N)) u.twiddle u.samples
    (Safe.levels (capacity N)) 0 1
  simp only [execute,program,ite_eq_left hN]
  exact ⟨rfl,hh,FastSieve.recovery hh,hc.2⟩

theorem correct (N : ℕ) : (counts N).size = N ∧
    ∀ i < N, (counts N).getD i 0 = ((rectangles (i+1)).card : ℤ) := by
  by_cases hn : 2 ≤ N
  · obtain ⟨a,_,b,_⟩ := verify hn (sourcesOK hn)
    rw [counts,a]
    exact ⟨b.1,b.2.1⟩
  · simpa only [counts,execute,program,Final.allCounts,ite_eq_right hn] using allCorrect N

theorem agrees (N : ℕ) : counts N = Final.allCounts N := by
  have a := correct N
  have b := allCorrect N
  apply Array.ext (a.1.trans b.1.symm)
  intro i hi hj
  have h := (a.2 i (hi.trans_eq a.1)).trans (b.2 i (hj.trans_eq b.1)).symm
  simpa [Array.getD_eq_getD_getElem?,hi,hj] using h

-- A load or output of a butterfly, a final complex combination, a scan
-- iteration, and a visit in the sieve each count as one constant-size job.
def jobs (N : ℕ) (a : Output) := a.loads + a.outputs + N+1 + a.counts.ticks

theorem jobBound (hn : 2 ≤ N) (h : admissible N (capacity N) u) :
    jobs N (execute N u) ≤ 64*N*(precision N+1) := by
  obtain ⟨a,_,b,c,d,_⟩ := verify hn h
  have hm := capacityBounds N
  have hp := capacityPrecision N
  have hg := (gridBounds _ (hn.trans hm.1)).2.1
  have hd := SharedFFT.stages (hn.trans hm.1)
  have he : Safe.levels (capacity N)*grid (capacity N) ≤ (precision N+3)*(8*N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hl : FastSieve.levels N ≤ precision N :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self).le
  have ht := b.2.2.1
  unfold FastSieve.workBound at ht
  rw [jobs,c,d,a]
  nlinarith only [ht,he,Nat.mul_le_mul_right N hl,show grid (capacity N) ≤ 8*N by omega,
    show 2 ≤ N from hn,Nat.zero_le (N*precision N)]

theorem sizes (N : ℕ) :
    let m := capacity N
    let u := sources N
    u.twiddle.size = grid m ∧ u.samples.size = grid m ∧
    u.main.size = N+1 ∧ u.scale.size = N+1 := by
  simp only [sources,digits,positiveDigits,Array.size_ofFn,and_self]

theorem result (hn : 2^32 ≤ N) :
    let M := capacity N
    let a := execute N (sources N)
    (counts N).size = N ∧
    (∀ i < N, (counts N).getD i 0 = ((rectangles (i+1)).card : ℤ)) ∧
    tableCharge N ≤ 4*tabConstant*N*(precision N+1) ∧
    readerJobs (Fixed.reader M) M ≤ 18944000*M ∧
    workBits M ≤ 9*precision N+98 ∧
    jobs N a ≤ 64*N*(precision N+1) ∧
    a.peak ≤ 16*N ∧
    FastSieve.certified N (coefficients N M (sources N)) := by
  have hN : 2 ≤ N := by omega
  have hm := capacityBounds N
  have hM := hN.trans hm.1
  obtain ⟨_,_,cert,_,_,hp⟩ := verify hN (sourcesOK hN)
  obtain ⟨_,_,hj,_⟩ := integerResult (N:=capacity N) (hn.trans hm.1) le_rfl
  refine ⟨(correct N).1,(correct N).2,tableCost hn,hj,?_,jobBound hN (sourcesOK hN),?_,cert⟩
  · have := bitsLinear hM
    have := capacityPrecision N
    omega
  · have := gridBounds _ hM
    omega

end
end Rectangles.Analysis.Line.ZTransform
