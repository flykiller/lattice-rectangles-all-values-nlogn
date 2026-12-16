import FlatRoute
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

def routedStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => routedRead N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => routedRead N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => routedRead N s w p [L.leaf] (b/L.mid*L.mid) b,
   fun e => routedRead N s w p [] (start L.leaf e) e⟩

theorem routedPrefixBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖Tree.read (balanced N) (routedStore N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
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
      (routedBound hN s w p _ _ _ ha) (routedBound hN s w p _ _ _ hb))
      (routedBound hN s w p _ _ _ hc)) (routedBound hN s w p [] _ _ hz)).trans_eq ?_
    ring

theorem routedRange (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (l r : ℕ) :
    ‖interval (balanced N) (routedStore N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (routedPrefixBound hN s w p r)
      (routedPrefixBound hN s w p (l-1))).trans_eq (by ring))
  · simp; positivity

def routedPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (routedStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (routedStore N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem routedPairBound (hN : 2 ≤ N) (s j : ℕ) (w : Bool) :
    ‖routedPair N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold routedPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact routedRange hN s f p _ _
    · simp; positivity
  · exact fun f p => routedRange hN s f p _ _

def routedLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, routedPair N s w j
def routedInput (N : ℕ) (s : ℕ) := pack (routedLayer N s false) (routedLayer N s true)
theorem routedInputBound (hN : 2 ≤ N) (s : ℕ) :
    ‖routedInput N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖routedLayer N s w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold routedLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => routedPairBound hN s j w))
  rw [routedInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

def routedCount (N : ℕ) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (routedInput N)) n else 0

theorem routedCountCorrect {n : ℕ} (hn : n ≤ N) :
    routedCount N n = ((rectangles n).card : ℤ) := by
  unfold routedCount
  split
  · exact fastCertificate (by assumption) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun i _ => routedInputBound (by assumption) i) hn
  · rw [← Safe.countCorrect hn, Safe.count, ite_eq_right (by assumption)]
def terminalStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => terminalRead N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => terminalRead N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => terminalRead N s w p [L.leaf] (b/L.mid*L.mid) b,
   fun e => terminalRead N s w p [] (start L.leaf e) e⟩

def terminalPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (terminalStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (terminalStore N s f p) (max 1 (j-K)) ((j-1)/2))

def terminalLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, terminalPair N s w j

def terminalInput (N : ℕ) (s : ℕ) := pack (terminalLayer N s false) (terminalLayer N s true)

def terminalCount (N : ℕ) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (terminalInput N)) n else 0

theorem terminalPrefix (hN : 2^32 ≤ N) (s : ℕ) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    Tree.read (balanced N) (routedStore N s w p) e =
    Tree.read (balanced N) (terminalStore N s w p) e := by
  let L := balanced N
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  unfold Tree.read routedStore terminalStore
  dsimp only
  rw [routedEq hN (Nat.zero_le _) ha,routedEq hN ((Nat.div_mul_le_self _ _).trans hb) hb,
    routedEq hN ((Nat.div_mul_le_self _ _).trans hc) hc,routedEq hN hc he]

theorem terminalInterval (hN : 2^32 ≤ N) (s : ℕ) (w p : Bool) (l : ℕ) (hr : r ≤ N.sqrt) :
    interval (balanced N) (routedStore N s w p) l r =
    interval (balanced N) (terminalStore N s w p) l r := by
  unfold interval
  split
  · rw [terminalPrefix hN s w p hr,terminalPrefix hN s w p (show l-1 ≤ N.sqrt by omega)]
  · rfl

theorem terminalLayerEq (hN : 2^32 ≤ N) (s : ℕ) (w : Bool) :
    routedLayer N s w = terminalLayer N s w := by
  apply sum_congr rfl
  intro j hj
  have hj' : j < 2*N.sqrt := (mem_Ico.mp (mem_filter.mp hj).1).2
  unfold routedPair terminalPair
  dsimp only
  congr 1
  · funext f p
    split
    · exact terminalInterval hN s f p _ (by omega)
    · rfl
  · funext f p
    exact terminalInterval hN s f p _ (by omega)

theorem terminalCorrect (hN : 2^32 ≤ N) {n : ℕ} (hn : n ≤ N) :
    terminalCount N n = ((rectangles n).card : ℤ) := by
  have he : routedInput N = terminalInput N := by
    funext s
    rw [routedInput,terminalInput,terminalLayerEq hN,terminalLayerEq hN]
  rw [← routedCountCorrect hn,terminalCount,routedCount,he]

def countAll (N n : ℕ) :=
  if 2^32 ≤ N then terminalCount N n else routedCount N n

theorem countAllCorrect {n : ℕ} (hn : n ≤ N) :
    countAll N n = ((rectangles n).card : ℤ) := by
  unfold countAll
  split
  · exact terminalCorrect (by assumption) hn
  · exact routedCountCorrect hn
end Rectangles.Analysis.Line
