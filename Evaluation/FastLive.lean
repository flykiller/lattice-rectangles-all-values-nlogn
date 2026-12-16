import MemoCost

noncomputable section
namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Line.ZTransform Sweep Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s n : ℕ}

def treeSample (T : TablesOut) (N s : ℕ) (l : List Event) : VecZ :=
  let ids := l.map Prod.fst
  let f := fun w => (ids.map (Fixed.batchPair T N s w)).sum
  encode (Safe.workBits N) (pack (f false) (f true))

theorem liveValue (T : TablesOut) (hn : 2 ≤ N) (hs : s < grid N) {l : List Event}
    (h : Valid N (s+1) l) :
    treeSample T N s l = encode (Safe.workBits N) (Fixed.batchInput T N s) := by
  have he (w : Bool) :
      ((l.map Prod.fst).map (Fixed.batchPair T N s w)).sum = Fixed.batchLayer T N s w := by
    rw [((selected hn hs h).map _).sum_eq,Fixed.batchLayer,Safe.keys,← chosenSet hn s]
    exact (List.sum_toFinset _ ((List.nodup_range.filter _).filter _)).symm
  simp only [treeSample,he,Fixed.batchInput]

def stepTree (T : TablesOut) (N : ℕ) (a : Slots) (s : ℕ) (r : State) : State :=
  let fresh := a.getD s []
  let now := advance N s fresh r.live
  let visits := fresh.length + r.live.length
  ⟨now,r.data.push (treeSample T N s now),r.visits+visits,max r.peak visits⟩

def walk (T : TablesOut) (N n : ℕ) : State :=
  let a := schedule N (events N)
  n.fold (fun s _ r => stepTree T N a s r) ⟨[],#[],0,0⟩

theorem walkSpec (T : TablesOut) (hn : 2 ≤ N) (hg : n ≤ grid N) :
    (walk T N n).live = (Sweep.scan N n).live ∧
    (walk T N n).visits = (Sweep.scan N n).visits ∧
    (walk T N n).peak = (Sweep.scan N n).peak ∧
    (walk T N n).data.size = n ∧
    ∀ i < n, load (walk T N n).data i =
      encode (Safe.workBits N) (Fixed.batchInput T N i) := by
  induction n with
  | zero => simp [walk,Sweep.scan,Nat.fold_zero]
  | succ n ih =>
    have hs : n < grid N := hg
    obtain ⟨hl,hv,hp,sz,he⟩ := ih hs.le
    have hh := liveValue T hn hs (nextValid hs (invariant hn hs.le).1)
    have hw : walk T N (n+1) =
        stepTree T N (schedule N (events N)) n (walk T N n) := by
      simp only [walk,Nat.fold_succ]
    have hu : Sweep.scan N (n+1) =
        Sweep.step N (schedule N (events N)) n (Sweep.scan N n) := by
      simp only [Sweep.scan,Nat.fold_succ]
    rw [hw,hu]
    simp only [stepTree,Sweep.step,hl,hv,hp,Array.size_push,sz,true_and]
    intro i hi
    simp only [load,Array.getD_eq_getD_getElem?,Array.getElem?_push,sz]
    by_cases h : i = n
    · simpa only [h,ite_true,Option.getD_some,starts,Array.getD_eq_getD_getElem?] using! hh
    · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]
      exact he i (by omega)

def samples (N : ℕ) :=
  if 2^32 ≤ N then (walk (integerBuild N) N (grid N)).data else Cached.samples N

theorem sampleSpec (hn : 2 ≤ N) :
    (samples N).size = grid N ∧ ∀ i < grid N,
    ‖unpack (Safe.workBits N) (load (samples N) i) - Safe.prunedData N i‖ ≤
      2*stepSize (Safe.workBits N) := by
  unfold samples
  split
  · rename_i h
    obtain ⟨_,_,_,sz,he⟩ := walkSpec (integerBuild N) hn (le_refl (grid N))
    refine ⟨sz,fun i hi => ?_⟩
    rw [he i hi,two_mul]
    have hb := Fixed.nodeInputBound (preciseComplete h) h hi
    rw [buildEq h] at hb
    have ht : integerBuild N = Fixed.build N := by
      simp only [integerBuild,Fixed.build,show integerAll N = putAll N from funext (integerAllEq N)]
    rw [ht]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (encodeBound _ _) hb)
  · refine ⟨(Cached.follows N (grid N)).2.2.2,fun i hi => ?_⟩
    rw [two_mul]
    exact (Cached.accurate hn (le_refl (grid N)) i hi).trans (le_add_of_nonneg_right (small _))

end Rectangles.Analysis.Digits.Fast
