import LeafRead
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

def referenceStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => routedRead N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => routedRead N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => routedRead N s w p [L.leaf] (b/L.mid*L.mid) b,
   leafTail N s w p⟩

theorem referencePrefixBound (hN : 2^32 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖Tree.read (balanced N) (referenceStore N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*tolerance N s := by
  let L := balanced N
  have ht := lengths (by omega : 2 ≤ N)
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
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (routedBound (by omega : 2 ≤ N) s w p _ _ _ ha) (routedBound (by omega : 2 ≤ N) s w p _ _ _ hb))
      (routedBound (by omega : 2 ≤ N) s w p _ _ _ hc)) (leafTailBound hN s w p e)).trans_eq ?_
    ring

theorem referenceRange (hN : 2^32 ≤ N) (s : ℕ) (w p : Bool) (l r : ℕ) :
    ‖interval (balanced N) (referenceStore N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (referencePrefixBound hN s w p r)
      (referencePrefixBound hN s w p (l-1))).trans_eq (by ring))
  · simp; positivity

def referencePair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (referenceStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (referenceStore N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem referencePairBound (hN : 2^32 ≤ N) (s j : ℕ) (w : Bool) :
    ‖referencePair N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold referencePair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact referenceRange hN s f p _ _
    · simp; positivity
  · exact fun f p => referenceRange hN s f p _ _

def referenceLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, referencePair N s w j
def referenceInput (N : ℕ) (s : ℕ) := pack (referenceLayer N s false) (referenceLayer N s true)
theorem referenceInputBound (hN : 2^32 ≤ N) (s : ℕ) :
    ‖referenceInput N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖referenceLayer N s w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold referenceLayer Safe.keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => referencePairBound hN s j w))
  rw [referenceInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith


def leafStore (N s : ℕ) (w p : Bool) : Tables :=
  { localStore N s w p with tail := leafTail N s w p }

theorem leafPrefix (hn : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    Tree.read (balanced N) (leafStore N s w p) e =
    Tree.read (balanced N) (referenceStore N s w p) e := by
  have hh := localPrefix (by omega : 2 ≤ N) hs w p he
  have ht := terminalPrefix hn s w p he
  unfold Tree.read at hh ht ⊢
  split
  · rfl
  · rename_i h
    simp only [ite_eq_right h] at hh ht
    have he : (routedStore N s w p).tail e = (terminalStore N s w p).tail e :=
      routedEq hn ((startLe (balanced N).leaf e).trans he) he s w p []
    rw [he] at ht
    exact congrArg (fun z => z + leafTail N s w p e) ((add_right_cancel hh).trans (add_right_cancel ht).symm)

def leafPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (leafStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (leafStore N s f p) (max 1 (j-K)) ((j-1)/2))

def leafLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, leafPair N s w j

def leafInput (N : ℕ) (s : ℕ) := pack (leafLayer N s false) (leafLayer N s true)

theorem leafInterval (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l : ℕ) (hr : r ≤ N.sqrt) :
    interval (balanced N) (leafStore N s w p) l r =
    interval (balanced N) (referenceStore N s w p) l r := by
  unfold interval
  split
  · rw [leafPrefix hN hs w p hr,leafPrefix hN hs w p (show l-1 ≤ N.sqrt by omega)]
  · rfl

theorem leafLayerEq (hN : 2^32 ≤ N) (hs : s < grid N) (w : Bool) :
    leafLayer N s w = referenceLayer N s w := by
  apply sum_congr rfl
  intro j hj
  have hj' : j < 2*N.sqrt := (mem_Ico.mp (mem_filter.mp hj).1).2
  unfold leafPair referencePair
  dsimp only
  congr 1
  · funext f p
    split
    · exact leafInterval hN hs f p _ (by omega)
    · rfl
  · funext f p
    exact leafInterval hN hs f p _ (by omega)

def leafCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (leafInput N)) n
  else routedCount N n

theorem leafCountCorrect {n : ℕ} (hn : n ≤ N) :
    leafCount N n = ((rectangles n).card : ℤ) := by
  unfold leafCount
  split
  · rename_i h
    have hN : 2^32 ≤ N := h
    refine fastCertificate (by omega : 2 ≤ N) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) ?_ hn
    intro s hs
    have he : leafInput N s = referenceInput N s := by
      rw [leafInput,referenceInput,leafLayerEq hN hs,leafLayerEq hN hs]
    rw [he]
    exact referenceInputBound hN s
  · exact routedCountCorrect hn

end Rectangles.Analysis.Line
