import UniformCells
noncomputable section
namespace Rectangles.Analysis.Far
open Safe Finset Polynomial _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s b m n : ℕ}

def kept (N s m : ℕ) (S : Finset ℕ) :=
  farSet N s (uniformPlan N m).J (uniformPlan N m).H S

theorem driftBound (hN : 2 ≤ N) (s : ℕ) (hb : b ≤ N.sqrt) (hm : 0 < m) :
    |centerB N s b (uniformPlan N m).J - turns N s b| ≤ (uniformPlan N m).H/16 := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hg : 0 < growthR N := by linarith
  rw [centerB,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,slopeB]
  have hp : 0 < (uniformPlan N m).J := by unfold uniformPlan; dsimp; positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)/(2*(uniformPlan N m).J))]
  refine (mul_le_of_le_one_right (by positivity) (localInside _ _ _)).trans ?_
  unfold uniformPlan
  dsimp only
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (b:ℝ) ≤ N.sqrt := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_right (h.trans (le_mul_of_one_le_right (by positivity) he)) (Nat.cast_nonneg (α := ℝ) m)]

theorem nested (hN : 2 ≤ N) (s : ℕ) (hm : 0 < m) (hmn : 2*m ≤ n)
    (S : Finset ℕ) (hb : ∀ b ∈ S, b ≤ N.sqrt) :
    kept N s m S ⊆ kept N s n S := by
  intro b h
  obtain ⟨hs,hf⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hs,?_⟩
  have hn : 0 < n := by omega
  have h1 := driftBound hN s (hb b hs) hm
  have h2 := driftBound hN s (hb b hs) hn
  have hp : 0 < growthR N := by unfold growthR; positivity
  have ht : 2*(uniformPlan N n).H ≤ (uniformPlan N m).H := by
    unfold uniformPlan
    dsimp only
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 2*(m:ℝ) ≤ n := by exact_mod_cast hmn
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  have hh : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; positivity
  let a := centerB N s b (uniformPlan N m).J
  let d := centerB N s b (uniformPlan N n).J
  let t := turns N s b
  change (uniformPlan N m).H ≤ |a - ↑(round a)| at hf
  change (uniformPlan N n).H ≤ |d - ↑(round d)|
  have e : |a - ↑(round d)| ≤ |a-t| + |d-t| + |d - ↑(round d)| := by
    have e1 := abs_sub_le a t d
    rw [abs_sub_comm t d] at e1
    exact (abs_sub_le a d (↑(round d):ℝ)).trans (add_le_add e1 le_rfl)
  change |a-t| ≤ _ at h1
  change |d-t| ≤ _ at h2
  linarith only [hf,round_le a (round d),e,h1,h2,ht,hh]

theorem unchanged (N s : ℕ) (J : ℝ) (w : Bool) (a : ℕ → ℂ) (U : Finset ℕ)
    (v : Fin 94 → ℂ) (hv : Function.Injective v) :
    Lagrange.interpolate univ v (fun i => (polyPart N s J w a U).eval (v i)) =
      polyPart N s J w a U := by
  symm
  apply Lagrange.eq_interpolate hv.injOn
  exact Lagrange.degree_interpolate_lt _ Wide.distinct.injOn

theorem partBound (N s : ℕ) (w p : Bool) {H D J : ℝ} (hj : 0 < J) (hp : 0 < H)
    (hd : 2 ≤ D) (hm : (Nat.sqrt N:ℝ)*D ≤ H*J)
    (S U : Finset ℕ) (hb : ∀ b ∈ S, b ≤ Nat.sqrt N)
    (hu : U ⊆ farSet N s J H S) :
    ‖(polyPart N s J w (wt N p) U).eval (localX N s J:ℂ) -
        ∑ b ∈ U, targetRow N s w p b‖ ≤ U.card * budgetCell D H w := by
  rw [polyEq,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => budgetCell D H w) ?_).trans_eq (by simp))
  intro b h
  obtain ⟨hs,hf⟩ := mem_filter.mp (hu h)
  have hh := meshSep hj hp (by linarith : 0 ≤ D) hm (hb b hs) hf
  rw [targetRow,← mul_sub,norm_mul,← sourceEq N s J w b]
  refine (mul_le_of_le_one_left (norm_nonneg _) (wtBound N p (hb b hs))).trans ?_
  exact Wide.farBound hh _ w hd (by simpa [Complex.norm_real,Real.norm_eq_abs] using localInside N s J)

def valuePart (N s m : ℕ) (w p : Bool) (U : Finset ℕ) :=
  let J := (uniformPlan N m).J
  (polyPart N s J w (wt N p) U).eval (localX N s J:ℂ)

def chain (N s : ℕ) (w p : Bool) : List ℕ → Finset ℕ → ℂ
  | [], S => ∑ b ∈ S, targetRow N s w p b
  | m::ms, S => valuePart N s m w p (kept N s m S) + chain N s w p ms (S \ kept N s m S)

theorem chainBound (N s : ℕ) (w p : Bool) (ms : List ℕ) (S : Finset ℕ)
    (hb : ∀ b ∈ S, b ≤ N.sqrt) {ε : ℝ} (he : 0 ≤ ε)
    (hv : ∀ m ∈ ms, valid N (uniformPlan N m) ∧
      budgetCell (uniformPlan N m).D (uniformPlan N m).H w ≤ ε) :
    ‖chain N s w p ms S - ∑ b ∈ S, targetRow N s w p b‖ ≤ S.card*ε := by
  induction ms generalizing S with
  | nil => simp [chain]; positivity
  | cons m ms ih =>
    obtain ⟨⟨hj,hp,hd,hm⟩,hc⟩ := hv m (by simp)
    let U := kept N s m S
    have hu : U ⊆ S := filter_subset _ _
    have hi := ih (S \ U) (fun b h => hb b (mem_sdiff.mp h).1)
      (fun a ha => hv a (by simp [ha]))
    have hh : ‖valuePart N s m w p U - ∑ b ∈ U, targetRow N s w p b‖ ≤ U.card*ε :=
      (partBound N s w p hj hp hd hm S U hb (by exact Subset.rfl)).trans
        (mul_le_mul_of_nonneg_left hc (by positivity))
    have hr := norm_add_le_of_le hh hi
    rw [← add_sub_add_comm,add_comm (∑ b ∈ U, targetRow N s w p b),
      sum_sdiff hu,← add_mul,add_comm (U.card:ℝ),← Nat.cast_add,card_sdiff_add_card_eq_card hu] at hr
    exact hr

theorem allowance (hN : 2 ≤ N) (s : ℕ) {m : ℕ} (hm : 0 < m)
    (hm' : m ≤ 2*N.sqrt) (w : Bool) :
    valid N (uniformPlan N m) ∧ budgetCell (uniformPlan N m).D (uniformPlan N m).H w ≤
      tolerance N s / N.sqrt := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hm0 : 0 < (m:ℝ) := by positivity
  let H := growthR N/(2*(m:ℝ))
  have hp : 0 < H := by unfold H; positivity
  have hc : H⁻¹ ≤ 4*N := by
    unfold H
    rw [inv_div,div_le_iff₀ hr']
    have h : (m:ℝ) ≤ 2*N := by exact_mod_cast (show m ≤ 2*N by have := Nat.sqrt_le_self N; omega)
    linarith only [h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]
  have hv : valid N (uniformPlan N m) := by
    unfold valid uniformPlan
    dsimp only
    refine ⟨by positivity,hp,by linarith,le_of_eq ?_⟩
    field_simp
    ring
  refine ⟨hv, (le_div_iff₀ (by positivity : 0 < (N.sqrt:ℝ))).mpr ?_⟩
  rw [mul_comm]
  have he := sufficient hN s H hp hc w
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have ha : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hh := le_refl (2*(N.sqrt:ℝ)*capF w H)
  change N.sqrt * budgetCell (8*growthR N) H w ≤ tolerance N s
  rw [budgetCell,show (4:ℝ)/(8*growthR N) = (2*growthR N)⁻¹ by field_simp; ring,inv_pow]
  let a := (2*growthR N)^94
  change (N.sqrt:ℝ)*(2*a⁻¹*capF w H) ≤ _
  rw [show (N.sqrt:ℝ)*(2*a⁻¹*capF w H) = 2*N.sqrt*capF w H/a by ring,div_le_iff₀ (by unfold a; positivity)]
  exact (hh.trans he).trans_eq (mul_comm _ _)

def chainEntry (N s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ) :=
  if r ≤ N.sqrt then chain N s w p ms (Ioc l r) else segment (targetRow N s w p) l r

theorem chainEntryBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (ms : List ℕ) (l r : ℕ)
    (hs : ∀ i ∈ ms, 0 < i ∧ i ≤ 2*N.sqrt) :
    ‖chainEntry N s w p ms l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  have hp := tolPos N s
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  unfold chainEntry
  split
  · rename_i hr
    refine (chainBound N s w p ms (Ioc l r) (fun _ h => (mem_Ioc.mp h).2.trans hr)
      (by positivity : 0 ≤ tolerance N s / N.sqrt)
      (fun i hi => allowance hN s (hs i hi).1 (hs i hi).2 w)).trans ?_
    rw [Nat.card_Ioc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [mul_comm (tolerance N s)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r-l ≤ N.sqrt by omega)) hp.le
  · simpa using hp.le

def pathStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => chainEntry N s w p [L.leaf,L.mid,L.top] 0 b,
   fun b => chainEntry N s w p [L.leaf,L.mid] (b/L.top*L.top) b,
   fun b => chainEntry N s w p [L.leaf] (b/L.mid*L.mid) b,
   fun e => segment (targetRow N s w p) (start L.leaf e) e⟩

theorem pathBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (e : ℕ) :
    ‖Tree.read (balanced N) (pathStore N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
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
    have hz (x : ℂ) : ‖x-x‖ ≤ tolerance N s := by rw [sub_self,norm_zero]; exact hp.le
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (chainEntryBound hN s w p _ _ _ ha) (chainEntryBound hN s w p _ _ _ hb))
      (chainEntryBound hN s w p _ _ _ hc)) (hz _)).trans_eq ?_
    ring

theorem pathRange (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (l r : ℕ) :
    ‖interval (balanced N) (pathStore N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (pathBound hN s w p r)
      (pathBound hN s w p (l-1))).trans_eq (by ring))
  · simp; positivity

def pathPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (pathStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (pathStore N s f p) (max 1 (j-K)) ((j-1)/2))

set_option maxHeartbeats 600000 in
theorem pathPairBound (hN : 2 ≤ N) (s j : ℕ) (w : Bool) :
    ‖pathPair N s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold pathPair amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact pathRange hN s f p _ _
    · simp; positivity
  · exact fun f p => pathRange hN s f p _ _

def pathLayer (N s : ℕ) (w : Bool) := ∑ j ∈ keys N s, pathPair N s w j
def pathInput (N : ℕ) (s : ℕ) := pack (pathLayer N s false) (pathLayer N s true)
theorem pathInputBound (hN : 2 ≤ N) (s : ℕ) :
    ‖pathInput N s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖pathLayer N s w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold pathLayer keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => pathPairBound hN s j w))
  rw [pathInput,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

def pathCount (N : ℕ) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (pathInput N)) n else 0

theorem pathCountCorrect {n : ℕ} (hn : n ≤ N) :
    pathCount N n = ((rectangles n).card : ℤ) := by
  unfold pathCount
  split
  · exact fastCertificate (by assumption) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun i _ => pathInputBound (by assumption) i) hn
  · rw [← Safe.countCorrect hn, Safe.count, ite_eq_right (by assumption)]
#print axioms pathCountCorrect

end Rectangles.Analysis.Far
