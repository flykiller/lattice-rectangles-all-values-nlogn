import FixedRoute
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s l i n b d D m r : ℕ} {w p : Bool} {T : Rows} {xs : List ℕ}

structure TablesOut where
  blocks : (Banks × Banks) × (Banks × Banks)
  tails : Cache × Cache
  index : Build.Book

def prepare (R : Reader) (N : ℕ) : TablesOut :=
  ⟨both (fun w => both (nodeBanks R N w)),both (putAll N),Build.book N⟩

def stagedStore (T : TablesOut) (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  let B := chooseBit (chooseBit T.blocks w) p
  ⟨Build.readLevel T.index N s L.top 0 (localScale N L.top) w p B.high,
   Build.readLevel T.index N s L.mid L.top (localScale N L.mid) w p B.mid,
   Build.readLevel T.index N s L.leaf L.mid (localScale N L.leaf) w p B.low,
   tailRead N s w p (chooseBit T.tails w)⟩

def batchPair (T : TablesOut) (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (stagedStore T N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (stagedStore T N s f p) (max 1 (j-K)) ((j-1)/2))

def batchLayer (T : TablesOut) (N s : ℕ) (w : Bool) :=
  ∑ j ∈ Safe.keys N s, batchPair T N s w j

def batchInput (T : TablesOut) (N s : ℕ) := pack (batchLayer T N s false) (batchLayer T N s true)

variable {R : Reader}
set_option maxHeartbeats 600000 in
theorem nodePrefixBound (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    ‖Tree.read (balanced N) (stagedStore (prepare R N) N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*wideTol N s := by
  let L := balanced N
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  obtain ⟨hl,hm,ht⟩ := nodeBanksOK hR hN w p
  have hu := Build.levelBound hN hs L.topPos le_rfl ha (hd _) (spanRoot N) ht
  rw [Nat.mul_zero] at hu
  have hv := Build.levelBound hN hs L.midPos h2 hb (hd _) (spanChild L.topPos (levels N).2.1) hm
  have hx := Build.levelBound hN hs L.pos (h1.trans h2) hc (hd _) (spanChild L.midPos (levels N).2.2.1) hl
  have hy := tailBound hN he s w p
  rw [← exactPrefix (balanced N)]
  unfold Tree.read
  split
  · have := widePos N s; simp; positivity
  · simp only [stagedStore,prepare,bitExact]
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hu hv) hx) hy).trans_eq (by ring)
theorem nodeRange (hR : precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l r : ℕ) (hr : r ≤ N.sqrt) :
    ‖interval (balanced N) (stagedStore (prepare R N) N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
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
    ‖batchPair (prepare R N) N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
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
    ‖batchInput (prepare R N) N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖batchLayer (prepare R N) N s w - pruned N w s‖ ≤ Safe.total N s * (8*wideTol N s) := by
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
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (batchInput (prepare R N) N)) n
  else routedCount N n

theorem readerCorrect (hR : precise N R) {n : ℕ} (hn : n ≤ N) :
    readerCount R N n = ((rectangles n).card : ℤ) := by
  unfold readerCount
  split
  · exact fastCertificate (by omega : 2 ≤ N) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun _ hs => nodeInputBound hR (by assumption) hs) hn
  · exact routedCountCorrect hn


-- Construct the two leaf caches once. Both the nodal evaluations and the
-- last partial leaf of each grid query use these same caches.
def build (N : ℕ) : TablesOut :=
  let cache := both (putAll N)
  let index := Build.book N
  let R := fromCache N index cache
  ⟨both (fun w => both (nodeBanks R N w)),cache,index⟩

def count (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (batchInput (build N) N)) n
  else routedCount N n

theorem buildEq (hn : 2^32 ≤ N) :
    prepare (complete N (reader N)) N = build N := by
  change prepare (complete N (reader N)) N = prepare (reader N) N
  simp only [prepare,both,banksEq (agreeComplete N (reader N)) hn]

theorem countCorrect {n : ℕ} (h : n ≤ N) : count N n = ((Geometry.rectangles n).card : ℤ) := by
  by_cases hn : 2^32 ≤ N
  · have hh := readerCorrect (preciseComplete hn) h
    rw [readerCount,ite_eq_left hn,buildEq hn] at hh
    rwa [count,ite_eq_left hn]
  · rw [count,ite_eq_right hn]
    exact routedCountCorrect h
end Rectangles.Analysis.Line.Fixed
