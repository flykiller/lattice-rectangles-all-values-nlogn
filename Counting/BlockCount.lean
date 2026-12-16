import BlockTree
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

def rollAll (N : ℕ) : Prepared :=
  ⟨both (fun w => both (rollBanks N w)),both (fillCache N)⟩

def stagedStore (T : Prepared) (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  let B := chooseBit (chooseBit T.blocks w) p
  ⟨rollRead N s L.top 0 (localScale N L.top) w p B.high,
   rollRead N s L.mid L.top (localScale N L.mid) w p B.mid,
   rollRead N s L.leaf L.mid (localScale N L.leaf) w p B.low,
   cacheTail N s w p (chooseBit T.tails w)⟩

set_option maxHeartbeats 600000 in
theorem stagedPrefixBound (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    ‖Tree.read (balanced N) (stagedStore (rollAll N) N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*wideTol N s := by
  let L := balanced N
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  obtain ⟨hl,hm,ht⟩ := rollBanksOK hN w p
  have hu := readAt hN hs L.topPos le_rfl ha (hd _) (spanRoot N) ht
  rw [Nat.mul_zero] at hu
  have hv := readAt hN hs L.midPos h2 hb (hd _) (spanChild L.topPos (levels N).2.1) hm
  have hx := readAt hN hs L.pos (h1.trans h2) hc (hd _) (spanChild L.midPos (levels N).2.2.1) hl
  have hy := (leafTailBound hN s w p e).trans (tolWide N s)
  rw [← exactPrefix (balanced N)]
  unfold Tree.read
  split
  · have := widePos N s; simp; positivity
  · simp only [stagedStore,rollAll,bitExact,cacheTailEq hN he]
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hu hv) hx) hy).trans_eq (by ring)
theorem stagedRange (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l r : ℕ) (hr : r ≤ N.sqrt) :
    ‖interval (balanced N) (stagedStore (rollAll N) N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*wideTol N s := by
  have ht := widePos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (stagedPrefixBound hN hs w p hr)
      (stagedPrefixBound hN hs w p (show l-1 ≤ N.sqrt by omega))).trans_eq (by ring))
  · simp; positivity

def stagedPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (stagedStore (rollAll N) N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (stagedStore (rollAll N) N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem stagedPairBound (hN : 2^32 ≤ N) (hs : s < grid N) {j : ℕ} (hj : j < 2*N.sqrt) (w : Bool) :
    ‖stagedPair N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*wideTol N s) := by
  have ht := widePos N s
  rw [← rowEq]
  unfold stagedPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*wideTol N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact stagedRange hN hs f p _ _ (by omega)
    · simp; positivity
  · exact fun f p => stagedRange hN hs f p _ _ (by omega)

def stagedLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, stagedPair N s w j
def stagedInput (N : ℕ) (s : ℕ) := pack (stagedLayer N s false) (stagedLayer N s true)
theorem stagedInputBound (hN : 2^32 ≤ N) (hs : s < grid N) :
    ‖stagedInput N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖stagedLayer N s w - pruned N w s‖ ≤ Safe.total N s * (8*wideTol N s) := by
    unfold stagedLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => stagedPairBound hN hs (mem_Ico.mp (mem_filter.mp hj).1).2 w))
  rw [stagedInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  exact wideGain N s

def stagedCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (stagedInput N)) n
  else routedCount N n

theorem stagedCountCorrect {n : ℕ} (hn : n ≤ N) :
    stagedCount N n = ((rectangles n).card : ℤ) := by
  unfold stagedCount
  split
  · exact fastCertificate (by omega : 2 ≤ N) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun _ hs => stagedInputBound (by assumption) hs) hn
  · exact routedCountCorrect hn

end Rectangles.Analysis.Line
