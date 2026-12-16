import SweepBudget
namespace Rectangles.Analysis.Digits.Sweep
open Line Line.ZTransform Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure State where
  live : List Event
  data : Array VecZ
  visits : ℕ
  peak : ℕ

def step (N : ℕ) (a : Slots) (s : ℕ) (r : State) : State :=
  let fresh := a.getD s []
  let activeNow := advance N s fresh r.live
  let count := fresh.length + r.live.length
  ⟨activeNow,r.data.push (atPoint N s activeNow),r.visits+count,max r.peak count⟩

def scan (N n : ℕ) : State :=
  let a := schedule N (events N)
  n.fold (fun s _ r => step N a s r) ⟨[],#[],0,0⟩

def result (N : ℕ) := scan N (grid N)

variable {N n : ℕ}

theorem invariant (hn : 2 ≤ N) (hg : n ≤ grid N) :
    let r := scan N n
    Valid N n r.live ∧ r.data.size = n ∧
    (∀ i < n, load r.data i = (sampleCode N i).eval (Safe.workBits N)) ∧
    r.visits + r.live.length =
      ∑ i ∈ range n, ((starts N i).length + (chosenList N i).length) ∧
    r.peak ≤ 4*N + 2*N.sqrt := by
  induction n with
  | zero =>
    simp only [scan,Nat.fold_zero,Array.size_empty,List.length_nil,range_zero,
      sum_empty,Nat.zero_add,Nat.zero_le,true_and]
    exact ⟨initial N,fun i hi => by omega,True.intro⟩
  | succ n ih =>
    have hs : n < grid N := hg
    obtain ⟨hv,sz,he,ht,hp⟩ := ih hs.le
    have hc : (starts N n).length ≤ 4*N := by
      rw [starts,(slotSpec N _).2 n hs]
      exact (List.length_filter_le _ _).trans (eventCount N)
    have hl := liveSize hn hs.le hv
    have hnext := nextValid hs hv
    have hlen := (selected hn hs hnext).length_eq
    rw [List.length_map] at hlen
    have hstep : scan N (n+1) = step N (schedule N (events N)) n (scan N n) := by
      simp only [scan,Nat.fold_succ]
    rw [hstep]
    refine ⟨hnext,?_,?_,?_,?_⟩
    · simp only [step,Array.size_push,sz]
    · intro i hi
      have hh := pointEq hn hs hnext
      simp only [starts,Array.getD_eq_getD_getElem?] at hh
      simp only [step,load,Array.getD_eq_getD_getElem?,Array.getElem?_push,sz]
      by_cases h : i = n
      · simp [h,hh]
      · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]
        exact he i (by omega)
    · rw [sum_range_succ,← ht]
      unfold starts at hlen ⊢
      simp only [step,hlen]
      omega
    · simp only [step]
      exact max_le hp (Nat.add_le_add hc hl)

theorem dataEq (hn : 2 ≤ N) : (result N).data = Digits.samples N := by
  obtain ⟨_,hs,he,_,_⟩ := invariant hn (le_refl (grid N))
  apply Array.ext (hs.trans Array.size_ofFn.symm)
  intro i hi hj
  have hh : i < grid N := hi.trans_eq hs
  have h := he i hh
  simp only [load,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some] at h
  simpa only [Array.getElem_ofFn] using h

-- A visit is one candidate examined by the expiry filter.
theorem visitBound (hn : 2 ≤ N) :
    (result N).visits ≤ 4*N+40*N*reach N ∧ (result N).peak ≤ 4*N+2*N.sqrt := by
  obtain ⟨_,_,_,ht,hp⟩ := invariant hn (le_refl (grid N))
  rw [sum_add_distrib] at ht
  exact ⟨(Nat.le_add_right _ _).trans (ht.le.trans (Nat.add_le_add (allStarts N) (allChosen hn))),hp⟩

end Rectangles.Analysis.Digits.Sweep
