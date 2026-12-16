import LatticeQuery
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r e : ℕ}

def indicesZ (N s m l r : ℕ) :=
  (candidatesZ N s m l r).image (fun p => (readZ N s m p).1.toNat)

theorem indicesEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m) (s : ℕ) :
    indicesZ N s m l r = rest N s m l r := by
  have hd := (basisBound hm hk (middle N s m)).1
  have hi (i : ℕ) : (readZ N s m (keyZ N s m i)).1 = i :=
    congrArg Prod.fst (show readZ N s m (keyZ N s m i) = pointZ N s m i from decodeEncode hd _)
  rw [indicesZ,candidatesEq hm hk hlen,image_image]
  have he : (fun p => (readZ N s m p).1.toNat) ∘ (keyZ N s m) = id := by
    funext i; simp [hi]
  rw [he,image_id]

def partialsZ (f : ℕ → ℂ) : List ℕ → ℂ → List ℂ
  | [],a => [a]
  | i::is,a => a :: partialsZ f is (a+f i)

def rankZ (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::is => if i ≤ e then rankZ e is + 1 else 0

theorem readPartial (f : ℕ → ℂ) (e : ℕ) (is : List ℕ)
    (hs : List.Pairwise (· < ·) is) (a : ℂ) :
    (partialsZ f is a)[rankZ e is]? =
      some (a + ∑ i ∈ is.toFinset.filter (· ≤ e), f i) := by
  induction is generalizing a with
  | nil => simp [partialsZ,rankZ]
  | cons i is ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    have hn : i ∉ is.toFinset := by
      intro hi
      exact lt_irrefl i (hl i (List.mem_toFinset.mp hi))
    rw [partialsZ,rankZ,List.toFinset_cons,filter_insert]
    split
    · rename_i h
      rw [List.getElem?_cons_succ,ih ht,sum_insert (by simp [hn]),add_assoc]
    · rename_i h
      have hz : is.toFinset.filter (· ≤ e) = ∅ := by
        ext j
        simp only [mem_filter,List.mem_toFinset,Finset.notMem_empty,iff_false]
        intro hj
        have := hl j hj.1
        omega
      simp [hz]

def orderZ (N s m l r : ℕ) := (indicesZ N s m l r).sort (· ≤ ·)
def prefixZ (N s m l r : ℕ) (f : ℕ → ℂ) :=
  (partialsZ f (orderZ N s m l r) 0).toArray
def lookupZ (N s m l r e : ℕ) (f : ℕ → ℂ) :=
  (prefixZ N s m l r f).getD (rankZ e (orderZ N s m l r)) 0

theorem lookupExact (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (he : e ≤ r) (s : ℕ) (f : ℕ → ℂ) :
    lookupZ N s m l r e f = ∑ i ∈ rest N s m l e, f i := by
  have hh := readPartial f e (orderZ N s m l r) (List.sortedLT_iff_pairwise.mp (sortedLT_sort _)) 0
  have hu : (orderZ N s m l r).toFinset.filter (· ≤ e) = rest N s m l e := by
    rw [orderZ,sort_toFinset,indicesEq hm hk hlen]
    ext i
    simp only [mem_filter,memRest,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩; exact ⟨⟨ha,hd⟩,hc⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩; exact ⟨⟨⟨ha,hb.trans he⟩,hc⟩,hb⟩
  rw [hu,zero_add] at hh
  simp only [lookupZ,prefixZ,Array.getD_eq_getD_getElem?,List.getElem?_toArray,hh,Option.getD_some]

theorem prefixSpace (N s m l r : ℕ) (f : ℕ → ℂ) :
    (prefixZ N s m l r f).size ≤ (groupTile N s m l).card + 1 := by
  have hh (is : List ℕ) (a : ℂ) : (partialsZ f is a).length = is.length+1 := by
    induction is generalizing a with
    | nil => rfl
    | cons i is ih => simp [partialsZ,ih]
  rw [prefixZ,List.size_toArray,hh,orderZ,length_sort]
  exact Nat.add_le_add_right (card_image_le.trans (card_le_card (filter_subset _ _))) _

-- A step consumes one point or emits one rank. Fuel counts both kinds.
def sweepZ : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_,_ => []
  | _+1,_,_,[] => []
  | n+1,k,[],_::es => k :: sweepZ n k [] es
  | n+1,k,i::is,e::es =>
    if i ≤ e then sweepZ n (k+1) is (e::es)
    else k :: sweepZ n k (i::is) es

theorem sweepRanks (n k : ℕ) (xs es : List ℕ) (hs : List.Pairwise (· ≤ ·) es)
    (hn : xs.length+es.length ≤ n) :
    sweepZ n k xs es = es.map (fun e => k + rankZ e xs) := by
  induction n generalizing k xs es with
  | zero =>
    have : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,sweepZ]
  | succ n ih =>
    cases es with
    | nil => simp [sweepZ]
    | cons e es =>
      have ⟨hl,ht⟩ := List.pairwise_cons.mp hs
      simp only [List.length_cons] at hn
      cases xs with
      | nil =>
        rw [sweepZ,ih k [] es ht (by omega),List.map_cons,rankZ,Nat.add_zero]
      | cons i is =>
        simp only [List.length_cons] at hn
        rw [sweepZ]
        split
        · rename_i h
          rw [ih _ _ _ hs (by simp only [List.length_cons]; omega)]
          apply List.map_congr_left
          intro j hj
          have hij : i ≤ j := h.trans (by
            rcases List.mem_cons.mp hj with he|hm
            · exact he.ge
            · exact hl j hm)
          rw [rankZ,ite_eq_left hij]
          omega
        · rename_i h
          rw [ih _ _ _ ht (by simp only [List.length_cons]; omega),List.map_cons,
            rankZ,ite_eq_right h,Nat.add_zero]

def batchZ (N s m l r : ℕ) (f : ℕ → ℂ) (es : List ℕ) :=
  let xs := orderZ N s m l r
  let bank := prefixZ N s m l r f
  (sweepZ (xs.length+es.length) 0 xs es).map (fun i => bank.getD i 0)

theorem batchCorrect (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (s : ℕ) (f : ℕ → ℂ) (es : List ℕ) (hs : List.Pairwise (· ≤ ·) es)
    (he : ∀ e ∈ es, e ≤ r) :
    batchZ N s m l r f es = es.map (fun e => ∑ i ∈ rest N s m l e, f i) := by
  unfold batchZ
  dsimp only
  rw [sweepRanks _ _ _ _ hs le_rfl,List.map_map]
  apply List.map_congr_left
  intro e hi
  simp only [Function.comp_apply,zero_add]
  exact lookupExact hm hk hlen (he e hi) s f

theorem batchSteps (N s m l r : ℕ) (es : List ℕ)
    (hb : ((groupTile N s m l).card:ℝ) ≤ 192*(growthR N)^2) :
    (((orderZ N s m l r).length+es.length:ℕ):ℝ) ≤ 192*(growthR N)^2+es.length := by
  have hh : (indicesZ N s m l r).card ≤ (groupTile N s m l).card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  rw [orderZ,length_sort,Nat.cast_add]
  exact add_le_add_left ((Nat.cast_le.mpr hh).trans hb) _
end Rectangles.Analysis.Line
