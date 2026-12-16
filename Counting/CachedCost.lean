import CachedProgram
import CorrectionVisits

noncomputable section
namespace Rectangles.Analysis.Digits.Cached
open Line Spread Spread.TwoPass
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N : ℕ}

-- The arrays used here are those produced by the executable program.
-- These counters begin once the packet lists and the samples are ready.
def lateWork (N : ℕ) :=
  WindowDigits.jobs N (groupBits N) + (column N false).ticks + (column N true).ticks +
    (fastGroups N (weightData N)).ticks + Front.jobs N (parameters N)

def lateCells (N : ℕ) :=
  16*N.sqrt + 6*(Spread.sources N).card + 6*Safe.wideWidth N + MainFFT.len N +
    5*N.sqrt + 4*N + Front.cells N (parameters N)

theorem afterGeneration (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    lateWork N ≤ 7462*N*(precision N+1) ∧
    lateCells N ≤ 284*N+130 ∧
    ZTransform.contract N (Front.assemble N (Final.capacity N) (parameters N)) := by
  have h := valid hn
  refine ⟨(correct N).1,(correct N).2,?_,?_,Front.downstream hn h⟩
  · unfold lateWork
    nlinarith only [WindowDigits.jobsBound hn (weightBits N),columnWork hn false,columnWork hn true,
      (groupResult hn).2.1,(fastSpec N (weightData N)).2,Front.jobBound hn h,Nat.zero_le (N*precision N)]
  · have hl : MainFFT.len N ≤ 16*N := (Front.sizes hn).2.1
    have hc := Front.cellBound hn h
    have hs := sourcesBound N
    have hw := (widthBounds hn).2
    have hp := Seeds.precisionSmall hn
    have hk := Nat.sqrt_le_self N
    unfold lateCells Safe.wideWidth
    omega


-- Logical counters. A table insertion or lookup is counted separately
-- from the arithmetic needed to produce the stored values.
def inserted (N : ℕ) := 4*grid N*N.sqrt
def lookups (N : ℕ) := 11*requested N
def activeWork (N : ℕ) :=
  (Sweep.events N).length + 2*grid N + (compute N (grid N)).visits
def cells (N : ℕ) :=
  2*grid N + 2*(Sweep.events N).length + 4*(compute N (grid N)).peak +
    4*(N.sqrt+1) + N.sqrt + lateCells N

theorem insertedBounds (hn : 2 ≤ N) :
    4*N*N.sqrt ≤ inserted N ∧ inserted N ≤ 16*N*N.sqrt := by
  obtain ⟨hl,hu,_⟩ := gridBounds N hn
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem insertedExceeds (C L : ℕ) :
    ∃ n ≥ L, C*n*(precision n+1) < inserted n := by
  obtain ⟨n,hn,h⟩ := Sparse.correctionExceeds C L
  refine ⟨n,hn,?_⟩
  rw [Sparse.correctionVisits,List.length_range] at h
  exact h.trans_eq (by unfold inserted; ring)

theorem lookupBound (hn : 2 ≤ N) :
    lookups N ≤ 901120*N*(precision N+1) := by
  have hr : reach N ≤ 16*(128+2*precision N) := by unfold reach spanP; omega
  unfold lookups
  nlinarith only [activePairCount hn,Nat.mul_le_mul_left (40*N) hr,Nat.zero_le (N*precision N)]

theorem accounting (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    (Sparse.indexChecks N : ℝ) ≤ 256*N*Real.log N ∧
    Sparse.terms N + inserted N ≤ 272*N*N.sqrt ∧
    activeWork N + lookups N + lateWork N ≤ 990518*N*(precision N+1) ∧
    cells N ≤ 329*N+134 := by
  obtain ⟨hs,he,hw,hc,_⟩ := afterGeneration hn
  have hd := (follows N (grid N))
  obtain ⟨hi,hp⟩ := Sweep.bounds hn
  have hm : activeWork N = Sweep.indexWork N := by
    rw [activeWork,hd.2.1,Sweep.indexWork,Sweep.result]
  refine ⟨hs,he,Sparse.checksBound hn,?_,?_,?_⟩
  · exact (Nat.add_le_add (Sparse.termsBound N) (insertedBounds hn).2).trans_eq (by ring)
  · rw [hm]
    exact (Nat.add_le_add (Nat.add_le_add hi (lookupBound hn)) hw).trans_eq (by ring)
  · unfold Sweep.indexCells Sweep.result at hp
    rw [cells,hd.2.2.1]
    have := Nat.sqrt_le_self N
    omega

end Rectangles.Analysis.Digits.Cached
