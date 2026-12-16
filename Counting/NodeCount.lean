import NodeTree
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

variable {R : Reader}
def nodeAll (R : Reader) (N : ℕ) : Prepared :=
  ⟨both (fun w => both (nodeBanks R N w)),both (fillCache N)⟩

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

def roundedNodeCount (N n : ℕ) := readerCount (fixedReader N) N n

theorem roundedNodeCorrect {n : ℕ} (hn : n ≤ N) :
    roundedNodeCount N n = ((rectangles n).card : ℤ) := readerCorrect (preciseFixed N) hn

def readerJobs (R : Reader) (N : ℕ) := ∑ w : Bool, ∑ p : Bool, bankJobs N (nodeBanks R N w p)

theorem readerJobsEq (R : Reader) (N : ℕ) : readerJobs R N = totalJobs N := by
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro p _
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    ((bankJobsEq N _).trans (bankJobsEq N _).symm)

theorem nodeResult (hR : precise N R) (hN : 2^32 ≤ N) {n : ℕ} (hn : n ≤ N) :
    readerCount R N n = ((rectangles n).card : ℤ) ∧
    nodeBits N ≤ 9*precision N+74+matrixBits ∧
    readerJobs R N ≤ 18944000*N :=
  ⟨readerCorrect hR hn,nodeLinear (by omega),(readerJobsEq R N).le.trans (jobSharp hN)⟩
end Rectangles.Analysis.Line
