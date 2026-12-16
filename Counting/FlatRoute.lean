import SharedCount
import FlatScale
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

def flatBlock (N s m l r : ℕ) (w p : Bool) (ms : List ℕ) :=
  onlyFar N s w p ms (Ioc l r \ rest N s m l r) + flatRead N s m l r w p

theorem flatBlockBudget (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (ms : List ℕ)
    (hin : m ∈ ms) (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt)
    (hlen : r-l ≤ 2*rad N*m) (hg : suitable N m) (hf : flatTile N s m l r) (w p : Bool) :
    ‖flatBlock N s m l r w p ms - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  have hm := hs m hin
  have hu : rest N s m l r ⊆ Ioc l r := sdiff_subset
  let S := Ioc l r \ rest N s m l r
  have hcov (i : ℕ) (hi : i ∈ S) : ∃ k ∈ ms, i ∈ kept N s k S := by
    obtain ⟨h0,h1⟩ := mem_sdiff.mp hi
    have hh : i ∈ kept N s m (Ioc l r) := by
      by_contra hn
      exact h1 (mem_sdiff.mpr ⟨h0,hn⟩)
    exact ⟨m,hin,mem_filter.mpr ⟨hi,(mem_filter.mp hh).2⟩⟩
  have ht := lineChainBound (fun _ _ => []) hN s w p ms S
    (fun _ hi => (mem_Ioc.mp (mem_sdiff.mp hi).1).2.trans hr)
    (fun i hi => allowance hN s (hs i hi).1 (hs i hi).2 w)
  rw [← noTail N s w p ms S hcov] at ht
  have hx : 0 < growthR N := by unfold growthR; positivity
  have hh' : (uniformPlan N m).H ≤ 1/(512*growthR N) :=
    hg.1.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have ht' := (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ N.sqrt by exact_mod_cast hr) hd).trans hg.2
  have hh := norm_add_le_of_le ht (flatError hN hr hm.1 hm.2 hlen hf hh'  (ht'.trans (show 1/(56*growthR N) ≤ 1/(32*growthR N) by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)) w p)
  rw [← add_sub_add_comm,← add_mul,← Nat.cast_add] at hh
  unfold S at hh
  rw [sum_sdiff hu,card_sdiff_add_card_eq_card hu,Nat.card_Ioc] at hh
  refine hh.trans ?_
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (tolerance N s)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r-l ≤ N.sqrt by omega)) (tolPos _ _).le

def localScale (N d : ℕ) := max (baseScale N) d

def pickScale (N d l r : ℕ) :=
  if d ≤ (balanced N).top ∧ r-l ≤ 2*rad N*localScale N d then localScale N d
  else ceilingScale N

theorem scaleChoice (hN : 2 ≤ N) (hg : ready N) (hr : r ≤ N.sqrt) (l d : ℕ) :
    let m := pickScale N d l r
    baseScale N ≤ m ∧ m ≤ ceilingScale N ∧ r-l ≤ 2*rad N*m := by
  have hb : baseScale N ≤ ceilingScale N := le_min hg.1 (le_max_right _ _)
  unfold pickScale
  split
  · rename_i h
    exact ⟨le_max_left _ _,max_le hb (h.1.trans (topBound hN)),h.2⟩
  · exact ⟨hb,le_rfl,(Nat.sub_le _ _).trans (hr.trans
      ((levels N).1.trans (Nat.mul_le_mul_left _ (topBound hN))))⟩

def terminalRead (N s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ) :=
  let m := pickScale N (ms.getLast?.getD 0) l r
  let xs := ms ++ [m]
  if flatTile N s m l r then flatBlock N s m l r w p xs
  else sharedBlock N s m l r w p xs

theorem terminalBound (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hl : l ≤ N.sqrt)
    (hg : ready N) (ms : List ℕ)
    (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt) (w p : Bool) :
    ‖terminalRead N s w p ms l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  let m := pickScale N (ms.getLast?.getD 0) l r
  let xs := ms ++ [m]
  have hc : baseScale N ≤ m ∧ m ≤ ceilingScale N ∧ r-l ≤ 2*rad N*m :=
    scaleChoice hN hg hr l _
  have hp : 0 < baseScale N := by unfold baseScale rad; positivity
  have hi : m ∈ xs := by simp [xs]
  have ha (i : ℕ) (h : i ∈ xs) : 0 < i ∧ i ≤ 2*N.sqrt := by
    rcases List.mem_append.mp h with hh|hh
    · exact hs _ hh
    · rw [List.mem_singleton.mp hh]; exact ⟨hp.trans_le hc.1,hc.2.1.trans (capBound N)⟩
  have hlen : r-l ≤ 2*rad N*m := hc.2.2
  have hsuit := suitableFrom hg hc.1
  unfold terminalRead
  dsimp only
  split
  · rename_i h; exact flatBlockBudget hN hr xs hi ha hlen hsuit h w p
  · rename_i h; exact blockBudget hN hr xs hi ha hl hc.2.1 (suitableBox hsuit hr hlen h) w p

def routedRead (N s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ) :=
  if l ≤ N.sqrt ∧ r ≤ N.sqrt ∧ ready N then
    terminalRead N s w p ms l r
  else adaptiveRead N s w p ms l r

theorem routedBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ)
    (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt) :
    ‖routedRead N s w p ms l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  unfold routedRead
  split
  · rename_i h; exact terminalBound hN h.2.1 h.1 h.2.2 ms hs w p
  · exact adaptiveReadBound hN s w p ms l r hs

theorem routedEq (hN : 2^32 ≤ N) (hl : l ≤ N.sqrt) (hr : r ≤ N.sqrt)
    (s : ℕ) (w p : Bool) (ms : List ℕ) :
    routedRead N s w p ms l r = terminalRead N s w p ms l r := by
  rw [routedRead,ite_eq_left ⟨hl,hr,readyFrom hN⟩]
end Rectangles.Analysis.Line
