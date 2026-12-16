import MainFFT
namespace Rectangles.Analysis.Line.MainFFT
open Finset Fixed ZTransform FastSieve
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N M g k i : ℕ}

-- The third-order poles contribute the same vector to every multiple.
def multiples (g : ℕ) (v : VecZ) : ℕ → Meter VecZ → Meter VecZ
  | 0, t => t
  | k+1, t =>
    let j := g*(k+1)
    multiples g v k ⟨t.data.setIfInBounds j (load t.data j+v),t.ticks+1⟩

theorem multiplesSpec (hg : 0 < g) (v : VecZ) (k : ℕ) (t : Meter VecZ) :
    let r := multiples g v k t
    r.data.size = t.data.size ∧ r.ticks = t.ticks+k ∧
    ∀ i, 0 < i → i < t.data.size →
    load r.data i = load t.data i + if g ∣ i ∧ i/g ≤ k then v else 0 := by
  induction k generalizing t with
  | zero =>
    refine ⟨rfl,rfl,fun i hi _ => ?_⟩
    have e : ¬ (g ∣ i ∧ i/g ≤ 0) := by
      rintro ⟨h,u⟩
      have := Nat.div_pos (Nat.le_of_dvd hi h) hg
      omega
    rw [ite_eq_right e,add_zero]; rfl
  | succ k ih =>
    let j := g*(k+1)
    let s : Meter VecZ := ⟨t.data.setIfInBounds j (load t.data j+v),t.ticks+1⟩
    obtain ⟨a,b,c⟩ := ih s
    have sz : s.data.size = t.data.size := Array.size_setIfInBounds
    refine ⟨a.trans sz,b.trans (by dsimp [s]; omega),fun i hi hN => ?_⟩
    change load (multiples g v k s).data i = _
    rw [c i hi (by rwa [sz])]
    have hj : load s.data i = if j=i then load t.data i+v else load t.data i := by
      unfold s load
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
      by_cases h : j=i
      · subst i; simp [hN]
      · simp only [ite_eq_right h,Array.getD_eq_getD_getElem?]
    rw [hj]
    by_cases h : j=i
    · subst i
      have hd : g ∣ j := Nat.dvd_mul_right _ _
      have hq : j/g=k+1 := Nat.mul_div_cancel_left _ hg
      simp [hd,hq]
    · have hnot : ¬ (g ∣ i ∧ i/g = k+1) := by
        rintro ⟨hd,hq⟩
        apply h
        unfold j; rw [← hq,Nat.mul_div_cancel' hd]
      have he : (g ∣ i ∧ i/g ≤ k+1) ↔ (g ∣ i ∧ i/g ≤ k) := by omega
      simp only [ite_eq_right h,he]

def divideScan (N k : ℕ) (x : Array VecZ) :=
  k.fold (fun j _ t => multiples (j+1) (load x (j+1)) (N/(j+1)) ⟨t.data,t.ticks+1⟩)
    (⟨Array.replicate (N+1) (0,0),N+1⟩ : Meter VecZ)

theorem divideSpec (N k : ℕ) (x : Array VecZ) :
    let t := divideScan N k x
    t.data.size = N+1 ∧ t.ticks = N+1+k+∑ g ∈ Ico 1 (k+1), N/g ∧
    ∀ i, 0 < i → i ≤ N → load t.data i = ∑ g ∈ Ico 1 (k+1), if g ∣ i then load x g else 0 := by
  induction k with
  | zero =>
    simp [divideScan,load,Array.getD_eq_getD_getElem?]
    intro i _ hi
    rw [Array.getElem?_eq_getElem (by rw [Array.size_replicate]; omega), Array.getElem_replicate]
    rfl
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    let s := divideScan N k x
    have he : divideScan N (k+1) x =
        multiples (k+1) (load x (k+1)) (N/(k+1)) ⟨s.data,s.ticks+1⟩ := by
      rw [divideScan,Nat.fold_succ]; rfl
    obtain ⟨sz,hv,hr⟩ := multiplesSpec (Nat.succ_pos k) (load x (k+1)) (N/(k+1)) ⟨s.data,s.ticks+1⟩
    rw [he]
    refine ⟨sz.trans a,hv.trans ?_,fun i hi hu => ?_⟩
    · rw [← sum_Ico_consecutive _ (by omega : 1 ≤ k+1) (Nat.le_succ _),
        Nat.Ico_succ_singleton,sum_singleton]
      dsimp only [s]; omega
    · have hj : i < s.data.size := by unfold s; rw [a]; omega
      rw [hr i hi hj,← sum_Ico_consecutive _ (by omega : 1 ≤ k+1) (Nat.le_succ _),
        Nat.Ico_succ_singleton,sum_singleton]
      simp only [s,c i hi hu,Nat.div_le_div_right hu,and_true]

def groups (M : ℕ) := 2*M.sqrt-1

theorem divideWork (h : N ≤ M) (x : Array VecZ) :
    (divideScan N (groups M) x).ticks ≤ (precision M + 5)*M+1 := by
  rw [(divideSpec _ _ _).2.1]
  have hg : groups M ≤ 2*M := Nat.sub_le _ _ |>.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _))
  have hs : ∑ g ∈ Ico 1 (groups M+1), N/g ≤ (precision M+1+1)*N := by
    refine le_trans (sum_le_sum_of_subset ?_) (dyadicSum N (precision M+1))
    intro i hi
    rw [mem_Ico,pow_succ]
    have := precisionBound M
    have := mem_Ico.mp hi
    omega
  nlinarith only [hs,h,hg,Nat.mul_le_mul_left (precision M) h]

noncomputable section

def weight3 (M : ℕ) (g : ℕ) := Poles.grouped M.sqrt (weights M) true g
def close3 (M : ℕ) (x : Array VecZ) :=
  ∀ g ∈ Ico 1 (2*M.sqrt), ‖unpack (bits M) (load x g) - weight3 M g‖ ≤ stepSize (bits M)

theorem divisorError (hM : 2 ≤ M) (hn : N ≤ M) {x : Array VecZ} (h : close3 M x)
    (hi : 0 < i) (hu : i ≤ N) :
    ‖(i:ℂ)^2 * unpack (bits M) (load (divideScan N (groups M) x).data i) -
      Poles.third M.sqrt (weights M) true i‖ ≤ 1/256 := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < M)
  have he : groups M+1 = 2*M.sqrt := by unfold groups; omega
  rw [(divideSpec _ _ _).2.2 i hi hu,he,← sum_filter,unpackSum,Poles.third,
    ← mul_sub,norm_mul,norm_pow,Complex.norm_natCast,← sum_sub_distrib]
  let S := (Ico 1 (2*M.sqrt)).filter (fun g => g ∣ i)
  have hc : S.card ≤ 2*M := (card_filter_le _ _).trans (by
    rw [Nat.card_Ico]; have := Nat.sqrt_le_self M; omega)
  have h2 : (i:ℝ) ≤ 2^precision M := by exact_mod_cast (hu.trans hn).trans (precisionBound M)
  have ht : (S.card:ℝ) ≤ 2^(precision M+1) := by
    rw [pow_succ]; exact_mod_cast (by have := precisionBound M; omega : S.card ≤ 2^precision M*2)
  have hz : 0 ≤ stepSize (bits M) := by unfold stepSize; positivity
  have hsum : ‖∑ g ∈ S, (unpack (bits M) (load x g)-weight3 M g)‖ ≤ 2^(precision M+1)*stepSize (bits M) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j hj => h j (mem_filter.mp hj).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht hz
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) hsum (norm_nonneg _) (by positivity)).trans ?_
  rw [stepSize,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  rw [show (256:ℝ)=2^8 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold bits magnitude; omega)

end
end Rectangles.Analysis.Line.MainFFT
