import SamplePath
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N t k m l r : ℕ} {u : ℝ} {q : Job}

def focus (N t k l r : ℕ) (u : ℝ) (w p : Bool) :=
  if flatTile N t k l r then rowLookup N t k l r u w p
  else boxLookup N u (orientZ N u (tileChart N t k l r)) w p

theorem focusCard (hn : 2^32 ≤ N) (hk : baseScale N ≤ k) (ht : k ≤ ceilingScale N)
    (hl : l ≤ r) (hr : r ≤ N.sqrt) (hd : r-l ≤ 2*rad N*k)
    (hc : closeTo N t k u) (w p : Bool) :
    ‖focus N t k l r u w p - atAngle N u w p (cluster N t k l r)‖ ≤
      (cluster N t k l r).card*(tolerance N u/N.sqrt) := by
  have hp := suitableFrom (readyFrom hn) hk
  have hN : 2 ≤ N := by omega
  have hk' : 0 < k := lt_of_lt_of_le (by unfold baseScale rad; positivity) hk
  have hx : 0 < growthR N := by unfold growthR; positivity
  unfold focus cluster
  split
  · rename_i h
    have he := (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ N.sqrt by exact_mod_cast hr)
      (show 0 ≤ depth N by unfold depth; positivity)).trans hp.2
    rw [rowLookupEq hk' (ht.trans (capBound N)) hd h _ _ _]
    exact flatError hc hn hr hk' (ht.trans (capBound N)) hd h
      (hp.1.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
      (he.trans (one_div_le_one_div_of_le (by positivity) (by linarith))) w p
  · rename_i h
    rw [boxLookupEq (orientFits (tileFits hc hN hr hk' (ht.trans (capBound N)) (suitableBox hp hr hd h)))]
    exact catalogueBudget hc hn hk' ht (hl.trans hr) hr (suitableBox hp hr hd h) w p

theorem focusBound (hn : 2^32 ≤ N) (hk : baseScale N ≤ k) (ht : k ≤ ceilingScale N)
    (hl : l ≤ r) (hr : r ≤ N.sqrt) (hd : r-l ≤ 2*rad N*k)
    (hc : closeTo N t k u) (w p : Bool) :
    ‖focus N t k l r u w p - atAngle N u w p (cluster N t k l r)‖ ≤ tolerance N u := by
  have hh := focusCard hn hk ht hl hr hd hc w p
  have hs : (cluster N t k l r).card ≤ N.sqrt :=
    (card_le_card clusterWithin).trans (by rw [Nat.card_Ioc]; omega)
  have hy := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hz := tolPos N u
  exact hh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hs :
    ((cluster N t k l r).card:ℝ) ≤ N.sqrt) (by positivity)).trans_eq (by field_simp))

def valid (N m : ℕ) : Job → Prop
  | .whole l r => l ≤ r ∧ r ≤ N.sqrt ∧ r-l ≤ leafM N
  | .focused k l r => baseScale N ≤ k ∧ k ≤ ceilingScale N ∧ k ∣ m ∧
      l ≤ r ∧ r ≤ N.sqrt ∧ r-l ≤ 2*rad N*k

def sample (N t : ℕ) (u : ℝ) (w p : Bool) (T : Cabinet) : Job → ℂ
  | .whole l r => shelfRead N u l (r-l) w p (lookupShelf N T (leafKey N u l))
  | .focused k l r => focus N t k l r u w p

def tableReader (N : ℕ) : Reader :=
  let cache := both (fillCache N)
  fun t m w p q j => quant (nodeBits N+1)
    (sample N t (nodeAngle N t m j) w p (chooseBit cache w) q)

theorem sampleBound (hn : 2^32 ≤ N) (hm : 0 < m) (hv : valid N m q)
    (t : ℕ) (j : Fin 94) (w p : Bool) :
    let x := nodeAngle N t m j
    ‖sample N t x w p (fillCache N w) q - runJob N t m w p q j‖ ≤ tolerance N x := by
  intro x
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  rw [jobAngleEq (by unfold bins; positivity : 0 < bins N m)]
  cases q with
  | whole l r =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [sample,lookupShelfEq hn (hl.trans hr),shelfReadEq,indicesOf]
    have he := leafReadError hn hd (l:=l) (by omega) x w p
    rw [Nat.add_sub_of_le hl] at he
    exact he
  | focused k l r =>
    obtain ⟨hk,ht,hd,hl,hr,ha⟩ := hv
    have hk' : 0 < k := lt_of_lt_of_le (by unfold baseScale rad; positivity) hk
    exact focusBound hn hk ht hl hr ha (nodeClose (by omega) hk' hm hd t j) w p

theorem tableBound (hn : 2^32 ≤ N) (hm : 0 < m) (hv : valid N m q)
    (t : ℕ) (j : Fin 94) (w p : Bool) :
    ‖tableReader N t m w p q j - runJob N t m w p q j‖ ≤ stepSize (nodeBits N) := by
  simp only [tableReader,bitExact]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (quantBound _ _) (sampleBound hn hm hv t j w p)).trans_eq ?_)
  rw [tolerance,stepSize,stepSize,pow_succ,mul_inv]
  ring

-- A total extension used only in the proof. The actual program is tableReader.
def extend (N : ℕ) : Reader :=
  fun t m w p q => if 0 < m ∧ valid N m q then tableReader N t m w p q else runJob N t m w p q

theorem extendPrecise (hn : 2^32 ≤ N) : precise N (extend N) := by
  intro t m w p q j
  unfold extend
  split
  · rename_i h; exact tableBound hn h.1 h.2 t j w p
  · rw [sub_self,norm_zero]; unfold stepSize; positivity
end Rectangles.Analysis.Line.Nodal
