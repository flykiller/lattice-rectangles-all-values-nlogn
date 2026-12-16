import SharedAccess
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

-- The empty branch never evaluates a residual series.
def onlyFar (N s : ℕ) (w p : Bool) : List ℕ → Finset ℕ → ℂ
  | [],_ => 0
  | m::ms,S => valuePart N s m w p (kept N s m S) + onlyFar N s w p ms (S \ kept N s m S)

theorem noTail (N s : ℕ) (w p : Bool) (ms : List ℕ) (S : Finset ℕ)
    (hc : ∀ i ∈ S, ∃ m ∈ ms, i ∈ kept N s m S) :
    onlyFar N s w p ms S = lineChain (fun _ _ => []) N s w p ms S := by
  induction ms generalizing S with
  | nil =>
    have he : S = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      obtain ⟨_,h,_⟩ := hc i hi
      simp at h
    simp [he,onlyFar,lineChain,evaluateRows]
  | cons m ms ih =>
    rw [onlyFar,lineChain,ih]
    intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    obtain ⟨k,hk,hf⟩ := hc i hs
    rcases List.mem_cons.mp hk with h|h
    · subst k; exact False.elim (hn hf)
    · exact ⟨k,h,mem_filter.mpr ⟨hi,(mem_filter.mp hf).2⟩⟩

def sharedBlock (N s m l r : ℕ) (w p : Bool) (ms : List ℕ) :=
  let C := tileChart N s m l r
  onlyFar N s w p ms (Ioc l r \ chartSet C) + catalogueRead N s (orientZ N s C) w p

theorem blockBudget (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (ms : List ℕ)
    (hin : m ∈ ms) (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt)
    (hl : l ≤ N.sqrt) (hlevel : m ≤ ceilingScale N) (he : enabled N s m l r) (w p : Bool) :
    ‖sharedBlock N s m l r w p ms - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  let C := tileChart N s m l r
  have hm := hs m hin
  have hu : chartSet C ⊆ Ioc l r := withinTile
  let S := Ioc l r \ chartSet C
  have hcov (i : ℕ) (hi : i ∈ S) : ∃ k ∈ ms, i ∈ kept N s k S := by
    obtain ⟨h0,h1⟩ := mem_sdiff.mp hi
    have hh : i ∈ kept N s m (Ioc l r) := by
      by_contra hn
      exact h1 (tileCovers hm.1 hm.2 he.2.2.1 s (mem_sdiff.mpr ⟨h0,hn⟩))
    exact ⟨m,hin,mem_filter.mpr ⟨hi,(mem_filter.mp hh).2⟩⟩
  have ht := lineChainBound (fun _ _ => []) hN s w p ms S
    (fun _ hi => (mem_Ioc.mp (mem_sdiff.mp hi).1).2.trans hr)
    (fun i hi => allowance hN s (hs i hi).1 (hs i hi).2 w)
  rw [← noTail N s w p ms S hcov] at ht
  have hh := norm_add_le_of_le ht (catalogueBudget hN hm.1 hlevel hl hr he w p)
  rw [← add_sub_add_comm,← add_mul,← Nat.cast_add] at hh
  unfold S at hh
  rw [sum_sdiff hu,card_sdiff_add_card_eq_card hu,Nat.card_Ioc] at hh
  refine hh.trans ?_
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (tolerance N s)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r-l ≤ N.sqrt by omega)) (tolPos _ _).le

def adaptiveRead (N s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ) :=
  let m := ms.getLast?.getD 0
  if m ∈ ms ∧ r ≤ N.sqrt ∧ l ≤ N.sqrt ∧ m ≤ ceilingScale N ∧ enabled N s m l r then sharedBlock N s m l r w p ms
  else lineChainEntry (whole N) N s w p ms l r

theorem adaptiveReadBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ)
    (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt) :
    ‖adaptiveRead N s w p ms l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  unfold adaptiveRead
  dsimp only
  split
  · rename_i h
    exact blockBudget hN h.2.1 ms h.1 hs h.2.2.1 h.2.2.2.1 h.2.2.2.2 w p
  · exact lineChainEntryBound _ hN s w p ms l r hs

def sharedPathStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => adaptiveRead N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => adaptiveRead N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => adaptiveRead N s w p [L.leaf] (b/L.mid*L.mid) b,
   fun e => adaptiveRead N s w p [] (start L.leaf e) e⟩

theorem sharedPathBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖Tree.read (balanced N) (sharedPathStore N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*tolerance N s := by
  let L := balanced N
  have ht := lengths hN
  have hm := (Nat.le_of_dvd L.topPos L.divides').trans ht
  have hl := (Nat.le_of_dvd L.midPos L.divides).trans hm
  have ha (i : ℕ) (hi : i ∈ [L.leaf,L.mid,L.top]) : 0 < i ∧ i ≤ 2*N.sqrt := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨L.pos,hl⟩
    · exact ⟨L.midPos,hm⟩
    · exact ⟨L.topPos,ht⟩
  have hb (i : ℕ) (hi : i ∈ [L.leaf,L.mid]) : 0 < i ∧ i ≤ 2*N.sqrt := by
    simp at hi
    exact ha i (by simp; tauto)
  have hc (i : ℕ) (hi : i ∈ [L.leaf]) : 0 < i ∧ i ≤ 2*N.sqrt := by
    simp at hi
    exact ha i (by simp [hi])
  rw [← exactPrefix (balanced N)]
  have hp := tolPos N s
  unfold Tree.read
  split
  · simp; positivity
  · rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    have hz (i : ℕ) (hi : i ∈ ([] : List ℕ)) : 0 < i ∧ i ≤ 2*N.sqrt := by simp at hi
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (adaptiveReadBound hN s w p _ _ _ ha) (adaptiveReadBound hN s w p _ _ _ hb))
      (adaptiveReadBound hN s w p _ _ _ hc)) (adaptiveReadBound hN s w p [] _ _ hz)).trans_eq ?_
    ring

theorem sharedPathRange (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (l r : ℕ) :
    ‖interval (balanced N) (sharedPathStore N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (sharedPathBound hN s w p r)
      (sharedPathBound hN s w p (l-1))).trans_eq (by ring))
  · simp; positivity

def sharedPathPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (sharedPathStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (sharedPathStore N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem sharedPathPairBound (hN : 2 ≤ N) (s j : ℕ) (w : Bool) :
    ‖sharedPathPair N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold sharedPathPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact sharedPathRange hN s f p _ _
    · simp; positivity
  · exact fun f p => sharedPathRange hN s f p _ _

def sharedPathLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, sharedPathPair N s w j
def sharedPathInput (N : ℕ) (s : ℕ) := pack (sharedPathLayer N s false) (sharedPathLayer N s true)
theorem sharedPathInputBound (hN : 2 ≤ N) (s : ℕ) :
    ‖sharedPathInput N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖sharedPathLayer N s w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold sharedPathLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => sharedPathPairBound hN s j w))
  rw [sharedPathInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

def sharedPathCount (N : ℕ) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (sharedPathInput N)) n else 0

theorem sharedPathCountCorrect {n : ℕ} (hn : n ≤ N) :
    sharedPathCount N n = ((rectangles n).card : ℤ) := by
  unfold sharedPathCount
  split
  · exact fastCertificate (by assumption) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun i _ => sharedPathInputBound (by assumption) i) hn
  · rw [← Safe.countCorrect hn, Safe.count, ite_eq_right (by assumption)]
#print axioms sharedPathCountCorrect

end Rectangles.Analysis.Line
