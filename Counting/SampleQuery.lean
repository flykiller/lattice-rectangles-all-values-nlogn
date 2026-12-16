import SampleDomain
noncomputable section
namespace Rectangles.Analysis.Line.Indexed
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s l i n b d D m r : ℕ} {w p : Bool} {T : Rows} {xs : List ℕ}

theorem precisionEnough (hn : 2 ≤ N) (s : ℕ) :
    Nodal.tolerance N (angle N s) ≤ tolerance N s := by
  have hp := totalPos N s
  have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : margin N s ≤ tolerance N s := by
    unfold margin tolerance
    apply div_le_div_of_nonneg_left (by unfold stepSize; positivity) (by positivity)
    nlinarith
  have hu := (coeffBudget hn s).trans ((div_le_self (by unfold margin stepSize; positivity) hk).trans he)
  refine le_trans ?_ hu
  have hx : stepSize (nodeBits N+1) ≤ stepSize (coeffBits N) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold nodeBits; omega))
  exact hx.trans (le_mul_of_one_le_left (by unfold stepSize; positivity) (by norm_num))

def nearResult (N s m l r : ℕ) (w p : Bool) :=
  Nodal.focus N s m l r (angle N s) w p

theorem clusterError (hn : 2^32 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hb : baseScale N ≤ m) (hl : l ≤ r) (hr : r ≤ N.sqrt) (hw : r-l ≤ 2*rad N*m)
    (s : ℕ) (w p : Bool) :
    ‖nearResult N s m l r w p - ∑ i ∈ cluster N s m l r, targetRow N s w p i‖ ≤
      (cluster N s m l r).card*(tolerance N s/N.sqrt) := by
  have hN : 2 ≤ N := by omega
  have he (i : ℕ) : Nodal.turns N (angle N s) i = turns N s i := by
    unfold Nodal.turns angle turns; ring
  have hc : Nodal.closeTo N s m (angle N s) := by
    intro i hi; rw [he]; exact driftBound hN s hi hm
  have hh := Nodal.focusCard hn hb ht hl hr hw hc w p
  have ha (i : ℕ) : Complex.exp (rawPhase N (angle N s) i) = safePoint N s ^ i := by
    rw [← Nodal.phaseEq _ _ _ 0,← phaseEq _ _ _ 0,Nodal.phaseAt,phaseAt,he]
  simp only [atAngle,kernel,ha] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (precisionEnough hN s) (by positivity)) (by positivity))

def rollRead (N s d D m : ℕ) (w p : Bool) (T : Rows) (b : ℕ) :=
  if b/D*D = b then 0 else
    stackEval N s ((T.getD (b/d) #[]).getD (cellNumber N s m) []) +
      nearResult N s m (b/D*D) b w p

theorem rollReadBound (hn : 2^32 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hb : baseScale N ≤ m) (hs : s < grid N) (hr : b ≤ N.sqrt) (hd : d ∣ b)
    (hw : b-b/D*D ≤ 2*rad N*m) (h : rowOK N d D m w p xs T) :
    ‖rollRead N s d D m w p T b - segment (targetRow N s w p) (b/D*D) b‖ ≤ wideTol N s := by
  rw [rollRead]
  split
  · rename_i he
    simpa [he,Tree.segment] using (widePos N s).le
  · rename_i he
    have hl := Nat.div_mul_le_self b D
    have hp : 0 < b := Nat.pos_of_ne_zero (fun hz => he (by simp [hz]))
    have hx := (h s b hs hp hr hd).2
    rw [anchorEq he] at hx
    have hu : cluster N s m (b/D*D) b ⊆ Ioc (b/D*D) b := clusterWithin
    have hh := norm_add_le_of_le hx ((clusterError hn hm ht hb hl hr hw s w p).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tolWide N s) (by positivity)) (by positivity)))
    rw [← add_sub_add_comm,← add_mul,← Nat.cast_add] at hh
    unfold outside at hh
    unfold cluster at hu hh
    rw [sum_sdiff hu,card_sdiff_add_card_eq_card hu,Nat.card_Ioc] at hh
    refine hh.trans ?_
    have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (wideTol N s)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-b/D*D ≤ N.sqrt by omega)) (widePos _ _).le

theorem readAt (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hb : b ≤ N.sqrt) (hv : d ∣ b) (hw : spans N d D (localScale N d))
    (h : goodRows N d D w p T) :
    ‖rollRead N s d D (localScale N d) w p T b -
      Tree.segment (targetRow N s w p) (b/D*D) b‖ ≤ wideTol N s := by
  obtain ⟨xs,hx⟩ := h
  have hh : b-b/D*D ≤ 2*rad N*localScale N d := by
    by_cases he : b/D*D = b
    · simp [he]
    rw [← anchorEq he]
    exact hw b hb hv
  exact rollReadBound hn (hd.trans_le (le_max_right _ _)) (scaleCap hn ht)
    (le_max_left _ _) hs hb hv hh hx

def stagedStore (T : Prepared) (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  let B := chooseBit (chooseBit T.blocks w) p
  ⟨rollRead N s L.top 0 (localScale N L.top) w p B.high,
   rollRead N s L.mid L.top (localScale N L.mid) w p B.mid,
   rollRead N s L.leaf L.mid (localScale N L.leaf) w p B.low,
   cacheTail N s w p (chooseBit T.tails w)⟩

def batchPair (T : Prepared) (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (stagedStore T N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (stagedStore T N s f p) (max 1 (j-K)) ((j-1)/2))

def batchLayer (T : Prepared) (N s : ℕ) (w : Bool) :=
  ∑ j ∈ Safe.keys N s, batchPair T N s w j

def batchInput (T : Prepared) (N s : ℕ) := pack (batchLayer T N s false) (batchLayer T N s true)

variable {R : Reader}
set_option maxHeartbeats 600000 in
theorem nodePrefixBound (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    ‖Tree.read (balanced N) (stagedStore (nodeAll R N) N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*wideTol N s := by
  let L := balanced N
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  obtain ⟨hl,hm,ht⟩ := nodeBanksOK hR hN w p
  have hu := readAt hN hs L.topPos le_rfl ha (hd _) (spanRoot N) ht
  rw [Nat.mul_zero] at hu
  have hv := readAt hN hs L.midPos h2 hb (hd _) (spanChild L.topPos (levels N).2.1) hm
  have hx := readAt hN hs L.pos (h1.trans h2) hc (hd _) (spanChild L.midPos (levels N).2.2.1) hl
  have hy := (leafTailBound hN s w p e).trans (tolWide N s)
  rw [← exactPrefix (balanced N)]
  unfold Tree.read
  split
  · have := widePos N s; simp; positivity
  · simp only [stagedStore,nodeAll,bitExact,cacheTailEq hN he]
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hu hv) hx) hy).trans_eq (by ring)
theorem nodeRange (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l r : ℕ) (hr : r ≤ N.sqrt) :
    ‖interval (balanced N) (stagedStore (nodeAll R N) N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*wideTol N s := by
  have ht := widePos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (nodePrefixBound hR hN hs w p hr)
      (nodePrefixBound hR hN hs w p (show l-1 ≤ N.sqrt by omega))).trans_eq (by ring))
  · simp; positivity

set_option maxHeartbeats 600000 in
theorem nodePairBound (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) {j : ℕ} (hj : j < 2*N.sqrt) (w : Bool) :
    ‖batchPair (nodeAll R N) N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*wideTol N s) := by
  have ht := widePos N s
  rw [← rowEq]
  unfold batchPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*wideTol N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact nodeRange hR hN hs f p _ _ (by omega)
    · simp; positivity
  · exact fun f p => nodeRange hR hN hs f p _ _ (by omega)

theorem nodeInputBound (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) :
    ‖batchInput (nodeAll R N) N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖batchLayer (nodeAll R N) N s w - pruned N w s‖ ≤ Safe.total N s * (8*wideTol N s) := by
    unfold batchLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => nodePairBound hR hN hs (mem_Ico.mp (mem_filter.mp hj).1).2 w))
  rw [batchInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  exact wideGain N s

def readerCount (R : Reader) (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (batchInput (nodeAll R N) N)) n
  else routedCount N n

theorem readerCorrect (hR : precise N R) {n : ℕ} (hn : n ≤ N) :
    readerCount R N n = ((rectangles n).card : ℤ) := by
  unfold readerCount
  split
  · exact fastCertificate (by omega : 2 ≤ N) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun _ hs => nodeInputBound hR (by assumption) hs) hn
  · exact routedCountCorrect hn

def count (N n : ℕ) := readerCount (Nodal.tableReader N) N n

theorem countCorrect {n : ℕ} (h : n ≤ N) : count N n = ((Geometry.rectangles n).card : ℤ) := by
  by_cases hn : 2^32 ≤ N
  · have hh := readerCorrect (Nodal.extendPrecise hn) h
    have he : nodeAll (Nodal.extend N) N = nodeAll (Nodal.tableReader N) N := by
      simp only [nodeAll,both,Nodal.banksEq hn]
    rw [readerCount,ite_eq_left hn,he] at hh
    rwa [count,readerCount,ite_eq_left hn]
  · rw [count,readerCount,ite_eq_right hn]
    exact routedCountCorrect h
end Rectangles.Analysis.Line.Indexed
