import WeightClip
import WideScatter

namespace Rectangles.Analysis.Spread.TwoPass
open Line Line.Fixed Line.ZTransform FastSieve Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The third-order table needs only K original real weights. Computing
-- the 2K tail sums independently still costs at most 2N additions.
def tails (K : ℕ) (u : Array ℤ) := Array.ofFn fun a : Fin (2*K) =>
  ((List.range K).map (fun h => if a.val ≤ K+h then u.getD h 0 else 0)).sum

def numer (p : Pair) := (p.1-p.2)*Nat.gcd p.1 (p.1+p.2)
def denom (p : Pair) := 2*p.1^2*(p.1+p.2)

def portion (r : Array ℤ) (p : Pair) : VecZ :=
  (r.getD p.1 0 * (numer p:ℤ) / (denom p:ℤ),0)

def groupScan (K : ℕ) (u : Array ℤ) :=
  let r := tails K u
  (pairs (2*K-1)).foldl
    (fun s p => addAt (Nat.gcd p.1 (p.1+p.2)) (portion r p) s)
    (⟨Array.replicate (2*K) (0,0),2*K*K+2*K⟩ : Meter VecZ)

def groupGuard (N : ℕ) := 2*precision N+6
def groupBits (N : ℕ) := MainFFT.bits N+groupGuard N

def makeGroups (N : ℕ) (u : Array ℤ) : Meter VecZ :=
  let r := groupScan N.sqrt u
  let D := (2:ℤ)^groupGuard N
  ⟨Array.ofFn (fun j : Fin (2*N.sqrt) => shrink D (load r.data j.val)),r.ticks+2*N.sqrt⟩

def weightData (N : ℕ) := WindowDigits.clipped N (groupBits N)

theorem weightBits (N : ℕ) : groupBits N ≤ 17*precision N+198 := by
  have := (MainFFT.widthBound N).2.1
  unfold groupBits groupGuard
  omega

noncomputable section
open Poles
open scoped Classical
variable {N K B a g : ℕ} {u : Array ℤ} {p : Pair}

theorem tailRead (ha : a < 2*K) (u : Array ℤ) :
    (tails K u).getD a 0 = ∑ h ∈ range K, if a ≤ K+h then u.getD h 0 else 0 := by
  let f := fun h => if a ≤ K+h then u.getD h 0 else 0
  have he : (List.range K).toFinset = range K := by ext; simp
  change _ = ∑ h ∈ range K, f h
  rw [← he,List.sum_toFinset f List.nodup_range]
  simp [tails,Array.getD_eq_getD_getElem?,ha,f]

theorem tailBound (hn : 2 ≤ N) (ha : a < 2*N.sqrt) :
    |value (groupBits N) ((tails N.sqrt (weightData N)).getD a 0) -
      phi N.sqrt (weights N) a| ≤ N.sqrt * stepSize (groupBits N) := by
  let H := groupBits N
  rw [tailRead ha,value,Int.cast_sum,div_eq_mul_inv,sum_mul,phi,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ range N.sqrt, stepSize H := by
      apply sum_le_sum
      intro h hh
      rw [← div_eq_mul_inv]
      have hh' := mem_range.mp hh
      by_cases hw : a ≤ N.sqrt+h
      · simp only [ite_eq_left hw]
        exact WindowDigits.clipAccurate hn H hh'
      · simp only [ite_eq_right hw,Int.cast_zero,zero_div,sub_zero,abs_zero]
        unfold stepSize; positivity
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem ratioBound (hp : p ∈ Poles.directions K) :
    0 < denom p ∧ (numer p:ℝ)/(denom p:ℝ) ≤ 1 := by
  obtain ⟨ha,hj,_,_⟩ := Poles.included hp
  have hd : 0 < denom p := by unfold denom; positivity
  have he : numer p ≤ p.1*p.1 :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _))
  have hu : p.1*p.1 ≤ denom p := by
    unfold denom
    rw [sq]
    exact (show p.1*p.1 ≤ 2*(p.1*p.1) by omega).trans (Nat.le_mul_of_pos_right _ hj)
  exact ⟨hd,(div_le_one (by positivity : 0 < (denom p:ℝ))).mpr (by exact_mod_cast he.trans hu)⟩

theorem portionError (hn : 2 ≤ N) (hp : p ∈ Poles.directions N.sqrt) :
    ‖unpack (groupBits N) (portion (tails N.sqrt (weightData N)) p) -
      scalar (weights N) N.sqrt true p * thirdWeight true p.1 (p.1+p.2)‖ ≤
      (N.sqrt+1:ℝ)*stepSize (groupBits N) := by
  let H := groupBits N
  let b := (tails N.sqrt (weightData N)).getD p.1 0
  let x := phi N.sqrt (weights N) p.1
  let c := (numer p:ℝ)/(denom p:ℝ)
  obtain ⟨hd,hu⟩ := ratioBound hp
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : p.1 < 2*N.sqrt := by
    simp only [Poles.directions,List.mem_toFinset,memPairs] at hp
    omega
  have hf := Seeds.floorDigit (b*(numer p:ℤ)) (denom p) (by exact_mod_cast hd)
  have he : |value H (b*(numer p:ℤ)/(denom p:ℤ)) - value H b*c| ≤ stepSize H := by
    rw [show value H b*c = ((↑(b*(numer p:ℤ)):ℝ)/(↑(denom p:ℤ):ℝ))/2^H by
      unfold value c; push_cast; ring]
    rw [value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^H),stepSize,← one_div]
    exact div_le_div_of_nonneg_right hf (by positivity)
  have hz : unpack H (portion (tails N.sqrt (weightData N)) p) =
      (value H (b*(numer p:ℤ)/(denom p:ℤ)):ℂ) := by
    apply Complex.ext <;> simp only [unpack,portion,value,b,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div]
  have hw : scalar (weights N) N.sqrt true p * thirdWeight true p.1 (p.1+p.2) =
      ((x*c:ℝ):ℂ) := by
    simp [scalar,Poles.factor,thirdWeight,x,c,numer,denom]
    ring
  rw [hw,hz,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (value H b*c) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg hc]
  have ht : |value H b-x| ≤ N.sqrt*stepSize H := tailBound hn ha
  have ht' := (mul_le_of_le_one_right (abs_nonneg (value H b-x)) hu).trans ht
  exact (add_le_add he ht').trans_eq (by unfold H; ring)

theorem groupSpec (K : ℕ) (u : Array ℤ) :
    let r := groupScan K u
    r.data.size = 2*K ∧ r.ticks = 2*K*K+2*K+(Poles.directions K).card ∧
    ∀ g < 2*K, load r.data g =
      ∑ p ∈ (Poles.directions K).filter (fun p => poleGcd p = g), portion (tails K u) p := by
  intro r
  let s : Meter VecZ := ⟨Array.replicate (2*K) (0,0),2*K*K+2*K⟩
  let v := portion (tails K u)
  let f := fun (p : Pair) (g : ℕ) => if poleGcd p = g then v p else 0
  let step := fun (z : Meter VecZ) (p : Pair) => addAt (poleGcd p) (v p) z
  have hs : s.data.size = 2*K := Array.size_replicate
  obtain ⟨ha,hb,hc⟩ := manyChanges step 1 f (fun z p => singleChange _ _ z) s (pairs (2*K-1))
  refine ⟨ha.trans hs,hb.trans ?_,fun j hj => (hc j (by rwa [hs])).trans ?_⟩
  · rw [Poles.directions,List.toFinset_card_of_nodup (uniquePairs _),mul_one]
  · have h0 : load s.data j = 0 := by
      simp [s,load,Array.getD_eq_getD_getElem?,hj]
    rw [h0,zero_add,sum_filter,Poles.directions,List.sum_toFinset _ (uniquePairs _)]

theorem groupError (hn : 2 ≤ N) (hg : g < 2*N.sqrt) :
    ‖unpack (groupBits N) (load (groupScan N.sqrt (weightData N)).data g) -
      MainFFT.weight3 N g‖ ≤ stepSize (MainFFT.bits N)/4 := by
  let S := (Poles.directions N.sqrt).filter (fun p => poleGcd p = g)
  have hs : S.card ≤ 4*N := (card_filter_le _ _).trans (directionCount N)
  have hc : (S.card:ℝ) ≤ 2^(precision N+2) := by
    rw [pow_add]
    exact_mod_cast (show S.card ≤ 2^precision N*2^2 by have := precisionBound N; omega)
  have hk : (N.sqrt:ℝ)+1 ≤ 2^(precision N+1) := by
    have hh : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    rw [pow_succ]
    exact_mod_cast (show N.sqrt+1 ≤ 2^precision N*2 by have := Nat.sqrt_le_self N; omega)
  rw [(groupSpec _ _).2.2 g hg,unpackSum,MainFFT.weight3,grouped,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun p hp => portionError hn (mem_filter.mp hp).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have he : 0 ≤ stepSize (groupBits N) := by unfold stepSize; positivity
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_right hk he) (by positivity) (by positivity)).trans ?_
  have h4 : stepSize (MainFFT.bits N)/4 = stepSize (MainFFT.bits N+2) := by
    rw [stepSize,stepSize,pow_add,mul_inv]
    ring
  rw [h4,← mul_assoc,← pow_add,stepSize,stepSize,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold groupBits groupGuard; omega)

theorem groupResult (hn : 2 ≤ N) :
    let r := makeGroups N (weightData N)
    r.data.size = 2*N.sqrt ∧ r.ticks ≤ 10*N ∧ MainFFT.close3 N r.data := by
  intro r
  obtain ⟨_,hc,_⟩ := groupSpec N.sqrt (weightData N)
  refine ⟨Array.size_ofFn,?_,?_⟩
  · have ht := directionCount N
    have hl := Nat.sqrt_le_self N
    have hs := Nat.sqrt_le N
    simp only [r,makeGroups,hc]
    linarith
  · intro j hj
    have h := (mem_Ico.mp hj).2
    simp only [r,makeGroups,loadFn _ h,shrinkEq (MainFFT.bits N)]
    have hu := groupError hn h
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (quantTight (MainFFT.bits N) _) hu).trans ?_)
    linarith

end
end Rectangles.Analysis.Spread.TwoPass
