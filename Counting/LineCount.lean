import LineArray
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s : ℕ}
abbrev Plan := ℕ → Finset ℕ → List Row
variable (rows : Plan)

def lineChain (N s : ℕ) (w p : Bool) : List ℕ → Finset ℕ → ℂ
  | [], S => evaluateRows N s w p (rows s S) S
  | m::ms, S => valuePart N s m w p (kept N s m S) + lineChain N s w p ms (S \ kept N s m S)

theorem lineChainBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (ms : List ℕ) (S : Finset ℕ)
    (hb : ∀ b ∈ S, b ≤ N.sqrt)
    (hv : ∀ m ∈ ms, valid N (uniformPlan N m) ∧
      budgetCell (uniformPlan N m).D (uniformPlan N m).H w ≤ (tolerance N s / N.sqrt)) :
    ‖lineChain rows N s w p ms S - ∑ b ∈ S, targetRow N s w p b‖ ≤ S.card*(tolerance N s / N.sqrt) := by
  induction ms generalizing S with
  | nil => exact rowsBound hN s w p _ S
  | cons m ms ih =>
    obtain ⟨⟨hj,hp,hd,hm⟩,hc⟩ := hv m (by simp)
    let U := kept N s m S
    have hu : U ⊆ S := filter_subset _ _
    have hi := ih (S \ U) (fun b h => hb b (mem_sdiff.mp h).1)
      (fun a ha => hv a (by simp [ha]))
    have hh : ‖valuePart N s m w p U - ∑ b ∈ U, targetRow N s w p b‖ ≤ U.card*(tolerance N s / N.sqrt) :=
      (partBound N s w p hj hp hd hm S U hb (by exact Subset.rfl)).trans
        (mul_le_mul_of_nonneg_left hc (by positivity))
    have hr := norm_add_le_of_le hh hi
    rw [← add_sub_add_comm,add_comm (∑ b ∈ U, targetRow N s w p b),
      sum_sdiff hu,← add_mul,add_comm (U.card:ℝ),← Nat.cast_add,card_sdiff_add_card_eq_card hu] at hr
    exact hr

def lineChainEntry (N s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ) :=
  if r ≤ N.sqrt then lineChain rows N s w p ms (Ioc l r) else segment (targetRow N s w p) l r

theorem lineChainEntryBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ)
    (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt) :
    ‖lineChainEntry rows N s w p ms l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  have hp := tolPos N s
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  unfold lineChainEntry
  split
  · rename_i hr
    refine (lineChainBound rows hN s w p ms (Ioc l r) (fun _ h => (mem_Ioc.mp h).2.trans hr)
      (fun i hi => allowance hN s (hs i hi).1 (hs i hi).2 w)).trans ?_
    rw [Nat.card_Ioc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [mul_comm (tolerance N s)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r-l ≤ N.sqrt by omega)) hp.le
  · simpa using hp.le

def linePathStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => lineChainEntry rows N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => lineChainEntry rows N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => lineChainEntry rows N s w p [L.leaf] (b/L.mid*L.mid) b,
   fun e => lineChainEntry rows N s w p [] (start L.leaf e) e⟩

theorem linePathBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖Tree.read (balanced N) (linePathStore rows N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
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
      (lineChainEntryBound rows hN s w p _ _ _ ha) (lineChainEntryBound rows hN s w p _ _ _ hb))
      (lineChainEntryBound rows hN s w p _ _ _ hc)) (lineChainEntryBound rows hN s w p [] _ _ hz)).trans_eq ?_
    ring

theorem linePathRange (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (l r : ℕ) :
    ‖interval (balanced N) (linePathStore rows N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (linePathBound rows hN s w p r)
      (linePathBound rows hN s w p (l-1))).trans_eq (by ring))
  · simp; positivity

def linePathPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (linePathStore rows N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (linePathStore rows N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem linePathPairBound (hN : 2 ≤ N) (s j : ℕ) (w : Bool) :
    ‖linePathPair rows N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold linePathPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact linePathRange rows hN s f p _ _
    · simp; positivity
  · exact fun f p => linePathRange rows hN s f p _ _

def linePathLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, linePathPair rows N s w j
def linePathInput (N : ℕ) (s : ℕ) := pack (linePathLayer rows N s false) (linePathLayer rows N s true)
theorem linePathInputBound (hN : 2 ≤ N) (s : ℕ) :
    ‖linePathInput rows N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖linePathLayer rows N s w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold linePathLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => linePathPairBound rows hN s j w))
  rw [linePathInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

def linePathCount (N : ℕ) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (linePathInput rows N)) n else 0

theorem linePathCountCorrect {n : ℕ} (hn : n ≤ N) :
    linePathCount rows N n = ((rectangles n).card : ℤ) := by
  unfold linePathCount
  split
  · exact fastCertificate (by assumption) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun i _ => linePathInputBound rows (by assumption) i) hn
  · rw [← Safe.countCorrect hn, Safe.count, ite_eq_right (by assumption)]
#print axioms linePathCountCorrect

end Rectangles.Analysis.Line
