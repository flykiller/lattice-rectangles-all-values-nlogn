import WideResult

noncomputable section
namespace Rectangles.Analysis.Spread.TwoPass
open Line Line.Fixed Line.ZTransform Finset Poles
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N a i : ℕ} {p : Pair}

theorem weightDigitBound (N : ℕ) (hi : i < N.sqrt) :
    (weightData N).getD i 0 ∈ Icc (0:ℤ) (2^(17*precision N+198)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (WindowDigits.clipBound (groupBits N) hi)
  exact mem_Icc.mpr ⟨hl,hu.trans (pow_le_pow_right₀ (by norm_num) (weightBits N))⟩

-- Arbitrary subsets also bound the partial sums before each update.
theorem sumLimit {α : Type} (s : Finset α) (f : α → ℤ) {u v : ℕ}
    (hc : s.card ≤ 2^u) (hf : ∀ i ∈ s, f i ∈ Icc (0:ℤ) (2^v)) :
    ∑ i ∈ s, f i ∈ Icc (0:ℤ) (2^(u+v)) := by
  rw [mem_Icc,pow_add]
  refine ⟨sum_nonneg (fun i hi => (mem_Icc.mp (hf i hi)).1),?_⟩
  have hu := sum_le_card_nsmul s f (2^v) (fun i hi => (mem_Icc.mp (hf i hi)).2)
  rw [nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem tailSubset (N : ℕ) (a : ℕ) {S : Finset ℕ} (hs : S ⊆ range N.sqrt) :
    (∑ i ∈ S, if a ≤ N.sqrt+i then (weightData N).getD i 0 else 0) ∈
      Icc (0:ℤ) (2^(18*precision N+198)) := by
  have hc : S.card ≤ 2^precision N := by
    refine (card_le_card hs).trans ?_
    rw [card_range]
    exact (Nat.sqrt_le_self N).trans (precisionBound N)
  rw [show 18*precision N+198 = precision N+(17*precision N+198) by omega]
  apply sumLimit _ _ hc
  intro i hi
  split
  · exact weightDigitBound N (mem_range.mp (hs hi))
  · exact mem_Icc.mpr ⟨le_rfl,by positivity⟩

theorem portionBounds (N : ℕ) (hp : p ∈ Poles.directions N.sqrt) :
    let b := (tails N.sqrt (weightData N)).getD p.1 0
    0 < denom p ∧ denom p ≤ 2^(3*precision N+5) ∧
    b * (numer p:ℤ) ∈ Icc (0:ℤ) (2^(20*precision N+200)) ∧
    (portion (tails N.sqrt (weightData N)) p).1 ∈ Icc (0:ℤ) (2^(18*precision N+198)) := by
  intro b
  obtain ⟨hd,hc⟩ := ratioBound hp
  have hnd : numer p ≤ denom p := by
    exact_mod_cast (div_le_one (by positivity : 0 < (denom p:ℝ))).mp hc
  have he : p.1 < 2*N.sqrt ∧ p.1+p.2 ≤ 2^(precision N+2) := by
    simp only [Poles.directions,List.mem_toFinset,memPairs] at hp
    have := Nat.sqrt_le_self N
    have := precisionBound N
    rw [pow_add]
    omega
  have hb : b ∈ Icc (0:ℤ) (2^(18*precision N+198)) := by
    unfold b
    rw [tailRead he.1]
    exact tailSubset N _ (Subset.refl _)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hb
  have h1 : p.1 ≤ 2^(precision N+1) := by
    have := Nat.sqrt_le_self N
    have := precisionBound N
    rw [pow_succ]
    omega
  have h2 : p.1^2 ≤ 2^(2*precision N+2) := by
    refine (Nat.pow_le_pow_left h1 2).trans_eq ?_
    rw [← pow_mul,show (precision N+1)*2 = 2*precision N+2 by omega]
  have h3 : numer p ≤ 2^(2*precision N+2) := by
    have ha := (Poles.included hp).1
    rw [numer]
    refine (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))).trans ?_
    rwa [← sq]
  refine ⟨hd,?_,mem_Icc.mpr ⟨by positivity,?_⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) he.2).trans_eq ?_
    rw [mul_comm 2 (2^_), ← pow_succ,← pow_add]
    congr 1
    omega
  · refine (mul_le_mul hu (show (numer p:ℤ) ≤ 2^(2*precision N+2) by exact_mod_cast h3)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add,show 18*precision N+198+(2*precision N+2) = 20*precision N+200 by omega]
  · exact Int.ediv_nonneg (mul_nonneg hl (by positivity)) (by positivity)
  · exact (Int.ediv_le_of_le_mul (by exact_mod_cast hd : (0:ℤ) < denom p)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnd : (numer p:ℤ) ≤ denom p) hl)).trans hu

theorem groupSubset (N : ℕ) {S : Finset Pair} (hs : S ⊆ Poles.directions N.sqrt) :
    (∑ p ∈ S, (portion (tails N.sqrt (weightData N)) p).1) ∈
      Icc (0:ℤ) (2^(19*precision N+200)) := by
  have hc : S.card ≤ 2^(precision N+2) := by
    rw [pow_add]
    have := (card_le_card hs).trans (directionCount N)
    have := precisionBound N
    omega
  rw [show 19*precision N+200 = precision N+2+(18*precision N+198) by omega]
  exact sumLimit S _ hc (fun p hp => (portionBounds N (hs hp)).2.2.2)

theorem fastAccumulatorFits (N : ℕ) (ha : a < 2*N.sqrt) :
    fits (19*precision N+202) (load (fastScan N (weightData N)).data a) := by
  rw [fastScanEq,(groupSpec _ _).2.2 a ha]
  let S := (Poles.directions N.sqrt).filter (fun p => poleGcd p = a)
  let r := tails N.sqrt (weightData N)
  have he : ∑ p ∈ S, portion r p = ((∑ p ∈ S, (portion r p).1), (0:ℤ)) := by
    induction S using Finset.induction_on with
    | empty => simp; rfl
    | insert x s hx ih =>
      rw [sum_insert hx,sum_insert hx,ih]
      exact Prod.ext rfl (zero_add _)
  have hu := groupSubset N (S:=S) (filter_subset _ _)
  obtain ⟨hl,hh⟩ := mem_Icc.mp hu
  rw [he]
  refine ⟨?_,by change |(0:ℤ)| < _; rw [abs_zero]; positivity⟩
  change |∑ p ∈ S, (portion r p).1| < _
  rw [abs_of_nonneg hl]
  exact hh.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem storageResult (hn : 2 ≤ N) :
    Front.correct N (tables N) ∧ work N ≤ 7462*N*(precision N+1) ∧
    cells N ≤ 284*N+130 ∧
    (∀ w j, j < MainFFT.len N →
      fits (113*precision N+1642) (load (raw N (bitsIn N) (packet N w)).data j)) ∧
    (∀ g, g < 2*N.sqrt →
      fits (19*precision N+202) (load (fastScan N (weightData N)).data g)) := by
  obtain ⟨h,hj,hc,_⟩ := result hn
  exact ⟨h,hj,hc,fun w _ h' => rawFits hn w h',fun _ h' => fastAccumulatorFits N h'⟩

end Rectangles.Analysis.Spread.TwoPass
