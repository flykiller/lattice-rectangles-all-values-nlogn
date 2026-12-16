import SweepArc
namespace Rectangles.Analysis.Digits.Sweep
open Finset
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

abbrev Slots := Array (List Event)
def put (N : ℕ) (e : Event) (a : Slots) :=
  let i := firstAt N e
  a.setIfInBounds i (e :: a.getD i [])

def schedule (N : ℕ) (l : List Event) : Slots :=
  l.foldr (put N) (Array.replicate (grid N) [])

def starts (N s : ℕ) := (schedule N (events N)).getD s []

def advance (N s : ℕ) (fresh old : List Event) :=
  (fresh ++ old).filter (fun e => s ≤ lastAt N e)

variable {N s : ℕ} {l : List Event}
theorem slotSpec (N : ℕ) (l : List Event) :
    (schedule N l).size = grid N ∧
    ∀ s < grid N, (schedule N l).getD s [] = l.filter (fun e => firstAt N e = s) := by
  induction l with
  | nil =>
    refine ⟨by simp [schedule],fun s hs => ?_⟩
    simp [schedule,Array.getD_eq_getD_getElem?,hs]
  | cons e l ih =>
    have h : schedule N (e::l) = put N e (schedule N l) := rfl
    rw [h]
    refine ⟨Array.size_setIfInBounds.trans ih.1,fun s hs => ?_⟩
    have hm : s < (schedule N l).size := by rwa [ih.1]
    unfold put
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,List.filter_cons]
    by_cases he : firstAt N e = s
    · simp [he,hm,ih.2 s hs]
    · simp only [ite_eq_right he,decide_eq_true_eq,← Array.getD_eq_getD_getElem?,ih.2 s hs]

def Valid (N n : ℕ) (l : List Event) : Prop :=
  l.Nodup ∧ ∀ e, e ∈ l ↔ e ∈ events N ∧ firstAt N e < n ∧ n ≤ lastAt N e + 1

theorem initial (N : ℕ) : Valid N 0 [] := by simp [Valid]

theorem nextValid (hs : s < grid N) (h : Valid N s l) :
    Valid N (s+1) (advance N s (starts N s) l) := by
  rw [starts,(slotSpec N _).2 s hs,advance]
  constructor
  · apply List.Nodup.filter
    refine List.nodup_append.mpr ⟨(eventsUnique N).filter _,h.1,?_⟩
    intro e he f hf hef
    subst f
    have := (h.2 e).mp hf
    have := of_decide_eq_true (List.mem_filter.mp he).2
    omega
  · intro e
    simp only [List.mem_filter,List.mem_append,decide_eq_true_eq,h.2]
    by_cases he : e ∈ events N <;> simp only [he,true_and,false_and,false_or]
    omega

theorem activeEvent (hn : 2 ≤ N) (hs : s < grid N) (h : Valid N (s+1) l) (j q : ℕ) :
    (j,q) ∈ l ↔ j ∈ chosenList N s ∧ turn N s j = q := by
  rw [h.2,memEvents]
  simp only [chosenList,List.mem_filter,List.mem_range,decide_eq_true_eq]
  by_cases hj : 0 < j
  · rw [Nat.lt_succ_iff,Nat.add_le_add_iff_right,inArc hn hj]
    have := turnBound (j:=j) hs
    constructor
    · rintro ⟨⟨a,b,_⟩,c,d⟩
      exact ⟨⟨⟨b,a⟩,d⟩,c⟩
    · rintro ⟨⟨⟨b,a⟩,d⟩,c⟩
      exact ⟨⟨a,b,by omega⟩,c,d⟩
  · omega

theorem selected (hn : 2 ≤ N) (hs : s < grid N) (h : Valid N (s+1) l) :
    (l.map Prod.fst).Perm (chosenList N s) := by
  have ht (e : Event) (he : e ∈ l) : e.2 = turn N s e.1 :=
    ((activeEvent hn hs h e.1 e.2).mp he).2.symm
  have nd : (l.map Prod.fst).Nodup := by
    refine h.1.map_on (fun a ha b hb he => Prod.ext he ?_)
    rw [ht a ha,ht b hb,he]
  refine List.perm_ext_iff_of_nodup nd ((List.nodup_range.filter _).filter _ ) |>.mpr ?_
  intro j
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k,q⟩,he,rfl⟩
    exact ((activeEvent hn hs h k q).mp he).1
  · intro hj
    exact ⟨(j,turn N s j),(activeEvent hn hs h _ _).mpr ⟨hj,rfl⟩,rfl⟩

end Rectangles.Analysis.Digits.Sweep
