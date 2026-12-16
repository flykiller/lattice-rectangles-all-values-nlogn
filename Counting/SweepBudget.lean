import SweepSchedule
namespace Rectangles.Analysis.Digits.Sweep
open Line Finset
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s : ℕ} {l : List Event}

theorem allStarts (N : ℕ) :
    (∑ s ∈ range (grid N), (starts N s).length) ≤ 4*N := by
  let f (l : List Event) (s : ℕ) := (l.filter (fun e => firstAt N e = s)).length
  have hc : ∀ a : List Event, (∑ s ∈ range (grid N), f a s) ≤ a.length := by
    intro a
    induction a with
    | nil => simp [f]
    | cons e a ih =>
      have he (s : ℕ) : f (e::a) s = f a s + if firstAt N e = s then 1 else 0 := by
        by_cases h : firstAt N e = s <;> simp [f,h]
      simp only [he,sum_add_distrib,sum_ite_eq,List.length_cons]
      split <;> omega
  have ht (s : ℕ) (hs : s ∈ range (grid N)) : (starts N s).length = f (events N) s := by
    rw [starts,(slotSpec N _).2 s (mem_range.mp hs)]
  rw [sum_congr rfl ht]
  exact (hc _).trans (eventCount N)

theorem allChosen (hn : 2 ≤ N) :
    (∑ s ∈ range (grid N), (chosenList N s).length) ≤ 40*N*reach N := by
  refine le_trans (le_of_eq ?_) (activePairCount hn)
  apply sum_congr rfl
  intro s _
  have nd : (chosenList N s).Nodup := (List.nodup_range.filter _).filter _
  rw [← List.toFinset_card_of_nodup nd,chosenSet hn]

theorem chosenSize (N s : ℕ) : (chosenList N s).length ≤ 2*N.sqrt :=
  (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans_eq List.length_range)

theorem liveSize (hn : 2 ≤ N) (hs : s ≤ grid N) (h : Valid N s l) :
    l.length ≤ 2*N.sqrt := by
  cases s with
  | zero =>
    have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e he => by
      have := (h.2 e).mp he
      omega)
    simp [he]
  | succ s =>
    have := (selected hn (Nat.lt_of_succ_le hs) h).length_eq
    rw [List.length_map] at this
    exact this.trans_le (chosenSize _ _)

theorem permute {a b : List ℕ} (h : a.Perm b) (f : ℕ → Code) :
    combine a f = combine b f := by
  unfold combine
  rw [h.length_eq]
  congr 1
  · exact (h.map _).sum_eq
  · funext B
    dsimp only
    congr 1
    exact (h.map _).sum_eq

def atPoint (N s : ℕ) (l : List Event) : VecZ :=
  let ids := l.map Prod.fst
  let c := fun w => combine ids (fun j => queryCode N s j w)
  (packed (c false) (c true)).eval (Safe.workBits N)

theorem pointEq (hn : 2 ≤ N) (hs : s < grid N) (h : Valid N (s+1) l) :
    atPoint N s l = (sampleCode N s).eval (Safe.workBits N) := by
  simp only [atPoint,permute (selected hn hs h),sampleCode,prunedCode]

end Rectangles.Analysis.Digits.Sweep
