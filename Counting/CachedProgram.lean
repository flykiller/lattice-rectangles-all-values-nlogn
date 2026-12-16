import CachedScan
namespace Rectangles.Analysis.Digits.Cached
open Line Line.Fixed Line.ZTransform Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def input (N : ℕ) : Input :=
  let m := (pairs (2*N.sqrt-1)).length
  let ds := (List.range (4*N.sqrt)).filter (fun d => 1 ≤ d)
  ⟨ds.flatMap (Sparse.row N m false),ds.flatMap (Sparse.row N m true),samples N⟩

def parameters (N : ℕ) := prepare N (input N)

def run (N : ℕ) : Array ℤ :=
  if 2 ≤ N then (Front.program N (parameters N)).counts.data else Array.replicate N 0

theorem inputEq (N : ℕ) : input N = computeInput N (samples N) := by
  have hd : ∀ d ∈ (List.range (4*N.sqrt)).filter (fun d => decide (1 ≤ d)), 0 < d :=
    fun d h => of_decide_eq_true (List.mem_filter.mp h).2
  simp only [input,computeInput,Digits.sources,Sparse.sameRows N _ _ hd]

theorem valid {N : ℕ} (hn : 2 ≤ N) :
    Front.valid (Final.capacity N) (parameters N) := by
  obtain ⟨_,hl,hh,hg,_,ha⟩ := tablesOK hn
  have he : parameters N = { tables N with samples := samples N } := by
    simp only [parameters,inputEq,Spread.TwoPass.prepare,computeInput,packetEq,runEq,(fastSpec N (weightData N)).1,tables]
  rw [he]
  refine ⟨(follows N (grid N)).2.2.2,hl,hh,hg,?_,ha⟩
  intro j hj
  rw [two_mul]
  exact (accurate hn (le_refl (grid N)) j hj).trans (le_add_of_nonneg_right (small _))

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  by_cases hn : 2 ≤ N
  · rw [run,ite_eq_left hn]
    exact Front.agreed hn (valid hn)
  · simpa only [run,ite_eq_right hn,Front.correct,Front.program] using Front.allCorrect N

theorem agrees (N : ℕ) : run N = Digits.run N := by
  obtain ⟨hs,he⟩ := correct N
  obtain ⟨hd,hf⟩ := Digits.correct N
  apply Array.ext (hs.trans hd.symm)
  intro i hi hj
  have h := (he i (hi.trans_eq hs)).trans (hf i (hj.trans_eq hd)).symm
  simpa [Array.getD_eq_getD_getElem?,hi,hj] using h

end Rectangles.Analysis.Digits.Cached
