import Sizing
noncomputable section
namespace Rectangles.Analysis.Far
open Safe Finset Geometry _root_.Rectangles.Analysis.Tree
variable {N s j : ℕ}

theorem convex (hN : 2 ≤ N) (f : ℕ → ℂ) {A : ℝ} (h : ∀ t < Nat.sqrt N, ‖f t‖ ≤ A) :
    ‖∑ t ∈ range (Nat.sqrt N), (weights N t:ℂ)*f t‖ ≤ A := by
  obtain ⟨hl,he⟩ := actualWeights N (by omega)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun t => weights N t * A) ?_).trans_eq ?_)
  · intro i hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hl _)]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (hl _)
  · rw [← sum_mul,he,one_mul]

open Real

/-- The factor z^t in a tail pays for one factor t, also in the moment. -/
theorem tailCaps {z : ℂ} {y : ℝ} (hy : 0 < y) (hz : ‖z‖ = exp (-y))
    {t : ℕ} (ht : 1 ≤ t) :
    ‖tail t z‖ ≤ y⁻¹ ∧ ‖dotTail t z‖ ≤ 3*(y⁻¹)^2 := by
  have he : ‖z‖ < 1 := by rw [hz]; exact exp_lt_one_iff.mpr (by linarith)
  have hr : 1-‖z‖ ≤ ‖1-z‖ := by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) z
  have hv : 0 < ‖1-z‖ := (sub_pos.mpr he).trans_le hr
  have hg : ‖geom z‖ ≤ y⁻¹ := by
    rw [geom,norm_div,div_le_iff₀ hv]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [hz,exp_neg]
    field_simp
    linarith only [add_one_le_exp y]
  have hm : ‖moment z‖ ≤ y⁻¹*(1+y⁻¹) := by
    rw [moment,norm_div,norm_pow,sq,div_mul_eq_div_div,div_eq_mul_inv (‖z‖ / ‖1-z‖)]
    have hn : ‖1-z‖⁻¹ ≤ 1+y⁻¹ :=
      (inv_anti₀ (sub_pos.mpr he) hr).trans (by rw [hz]; exact radialInv hy)
    rw [geom,norm_div] at hg
    exact mul_le_mul hg hn (by positivity) (by positivity)
  have hp : ‖z‖^t ≤ 1 := pow_le_one₀ (norm_nonneg _) he.le
  have hb : ‖z‖^t * t ≤ y⁻¹ := by
    rw [hz,← exp_nat_mul,mul_neg,exp_neg]
    have ha := add_one_le_exp ((t:ℝ)*y)
    field_simp
    linarith
  have hc : ‖z‖^t ≤ y⁻¹ :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ t by exact_mod_cast ht)).trans hb
  rw [tail,dotTail,norm_mul,norm_mul,norm_pow]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hp).trans hg,?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg
    (Nat.cast_nonneg _)) hm) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hy.le),
    mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hy.le),
    mul_le_mul_of_nonneg_right hp (sq_nonneg y⁻¹)]

theorem multiplier (hN : 2 ≤ N) (s : ℕ) (hj : 0 < j) :
    ‖dVal N (safePoint N s) j‖ ≤ (N:ℝ)/12 ∧
    ‖dDot N (safePoint N s) j‖ ≤ ((N:ℝ)^2/48) / (j:ℝ)^2 := by
  have hm := (gridAll N).1
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hy : 0 < (j:ℝ)*depth N := by unfold depth; positivity
  have hz : ‖safePoint N s^j‖ = exp (-(j*depth N)) := by
    have hr : boosted N = exp (-depth N) := by
      unfold boosted radius depth
      push_cast
      congr 1
      ring
    rw [norm_pow,safePoint,norm_mul,norm_pow,(Poles.primitiveRoot hm).norm'_eq_one hm.ne',
      one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,hr,abs_of_pos (exp_pos _),
      ← exp_nat_mul,mul_neg]
  have he : ‖safePoint N s^j‖ < 1 := by rw [hz]; exact exp_lt_one_iff.mpr (by linarith)
  have ha : ((j:ℝ)*depth N)⁻¹ ≤ (N:ℝ)/12/j := by
    rw [inv_le_iff_one_le_mul₀ hy]
    field_simp
    linarith only [depthGain hN]
  rw [dVal,dDot,averageTail N (by omega),averageDot N (by omega) he]
  constructor
  · apply convex hN
    intro t _
    refine (tailCaps hy hz (t:=N.sqrt+t) (by omega)).1.trans (ha.trans ?_)
    exact div_le_self (by positivity) (by exact_mod_cast hj)
  · apply convex hN
    intro t _
    refine (tailCaps hy hz (t:=N.sqrt+t) (by omega)).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

/-- Uniform gain of the two channels, with the factor for a block included. -/
theorem gainSum (hN : 2 ≤ N) (s : ℕ) :
    (1+Safe.total N s)*N.sqrt ≤ (N:ℝ)^3 := by
  let K := N.sqrt
  have hk : 0 < K := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hs : K^2 ≤ N := Nat.sqrt_le' N
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hc : ((indices K).card:ℝ) ≤ N := by
    rw [indices,Nat.card_Ico]
    have h : 2*K-1 ≤ N := by
      have hv : 2*K ≤ K^2+1 := by nlinarith [sq_nonneg ((K:ℤ)-1)]
      omega
    exact_mod_cast h
  let A : ℝ := K*(N:ℝ)^2/16
  let B : ℝ := 7*K*N/12
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hx (i : ℕ) (hi : i ∈ keys N s) :
      amp N s i ≤ A*(1/(i:ℝ)^2)+B := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hi).1
    have hu' : (i:ℝ)+1 ≤ 2*K := by exact_mod_cast hu
    obtain ⟨ha',hb'⟩ := multiplier hN s hl
    unfold amp gain
    change _*((i:ℝ)+K) + _*(2*i+3*K+2) ≤ _
    refine (add_le_add (mul_le_mul hb' (show (i:ℝ)+K ≤ 3*K by linarith)
      (by positivity) (by positivity)) (mul_le_mul ha'
      (show 2*(i:ℝ)+3*K+2 ≤ 7*K by linarith) (by positivity) (by positivity))).trans_eq ?_
    unfold A B
    ring
  have ht : Safe.total N s ≤ A*2 + N*B := by
    refine (sum_le_sum hx).trans ?_
    have ht : keys N s ⊆ indices K := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => by positivity)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (reciprocalSquare K hk) ha)
      (mul_le_mul_of_nonneg_right hc hb)
  have hl : 1+Safe.total N s ≤ K*(N:ℝ)^2 := by
    have hd : (4:ℝ) ≤ K*(N:ℝ)^2 :=
      le_trans (by nlinarith : (4:ℝ) ≤ (N:ℝ)^2) (le_mul_of_one_le_left (by positivity) hK)
    unfold A B at ht
    linarith
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) K)).trans ?_
  have hq : (K:ℝ)^2 ≤ N := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (N:ℝ))]

def growthR (N : ℕ) := (2:ℝ)^((precision N+9)/10)
def uniformPlan (N : ℕ) : Plans :=
  fun m => ⟨16*(Nat.sqrt N:ℝ)*m,growthR N/(2*(m:ℝ)),8*growthR N⟩

theorem sufficient (hN : 2 ≤ N) (s : ℕ) (H : ℝ) (hp : 0 < H)
    (hc : H⁻¹ ≤ 4*N) (w : Bool) :
    demand N s H w ≤ (2*growthR N)^94 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hb : capF w H ≤ 192*(N:ℝ)^2 := by
    unfold capF
    split
    · rw [div_eq_mul_inv,← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
        (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring)
    · rw [div_eq_mul_inv]
      nlinarith
  have hq : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have he : demand N s H w ≤ 2^14*(N:ℝ)^5 * 2^workBits N := by
    rw [demand,tolerance,stepSize,div_div_eq_mul_div,div_inv_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hx := mul_le_mul (gainSum hN s) hb hq (by positivity)
    linarith only [hx,show (0:ℝ) ≤ (N:ℝ)^5 by positivity]
  have ha : (N:ℝ) ≤ 2^precision N := by exact_mod_cast precisionBound N
  refine he.trans ?_
  calc
    _ ≤ 2^14*((2:ℝ)^precision N)^5 * 2^workBits N := by gcongr
    _ = (2:ℝ)^(14+precision N *5+workBits N) := by rw [pow_add,pow_add,pow_mul]
    _ ≤ 2^((1+(precision N+9)/10)*94) :=
      pow_le_pow_right₀ (by norm_num) (by have := workSharp N; omega)
    _ = _ := by rw [pow_mul,pow_add,pow_one,growthR]

theorem uniformEntries (hN : 2 ≤ N) (s : ℕ) {m b : ℕ} (hm : 0 < m)
    (hm' : m ≤ 2*Nat.sqrt N) (hb : b ≤ Nat.sqrt N) (w p : Bool) (l : ℕ) :
    entry N s w p (uniformPlan N m) l b =
      block N s (uniformPlan N m).J (uniformPlan N m).H w (wt N p) (Ioc l b) := by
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
  refine ite_eq_left ⟨hv,hb,?_⟩
  have he := sufficient hN s H hp hc w
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have ha : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hh : 2*(b:ℝ)*capF w H ≤ 2*(Nat.sqrt N:ℝ)*capF w H := by gcongr
  change b * budgetCell (8*growthR N) H w ≤ tolerance N s
  rw [budgetCell,show (4:ℝ)/(8*growthR N) = (2*growthR N)⁻¹ by field_simp; ring,inv_pow]
  let a := (2*growthR N)^94
  change (b:ℝ)*(2*a⁻¹*capF w H) ≤ _
  rw [show (b:ℝ)*(2*a⁻¹*capF w H) = 2*b*capF w H/a by ring,div_le_iff₀ (by unfold a; positivity)]
  exact (hh.trans he).trans_eq (mul_comm _ _)

theorem uniformCount {n : ℕ} (hn : n ≤ N) :
    cellCount N (uniformPlan N) n = ((rectangles n).card : ℤ) := cellCountCorrect _ hn

def slots (N m : ℕ) := (N.sqrt / m) * (16*N.sqrt*m)
theorem slotBound (N m : ℕ) : slots N m ≤ 16*N := by
  calc
    _ = 16*((N.sqrt/m*m)*N.sqrt) := by unfold slots; ring
    _ ≤ 16*(N.sqrt*N.sqrt) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem tableSize (N : ℕ) :
    slots N (balanced N).top + slots N (balanced N).mid + slots N (balanced N).leaf ≤ 48*N := by
  have := slotBound N (balanced N).top
  have := slotBound N (balanced N).mid
  have := slotBound N (balanced N).leaf
  omega

theorem lengths (hN : 2 ≤ N) : (balanced N).top ≤ 2*N.sqrt := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 2^Nat.clog 2 N.sqrt ≤ 2*N.sqrt := by
    by_cases h : 2 ≤ N.sqrt
    · exact (Spread.padBounds h).2.le
    · rw [show N.sqrt = 1 by omega,Nat.clog_one_right]
      decide
  exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (show 4*Nat.clog 2 N.sqrt/5 ≤ Nat.clog 2 N.sqrt by omega)).trans he

def directBlock (N s : ℕ) (w p : Bool) (m l b : ℕ) :=
  let P := uniformPlan N m
  block N s P.J P.H w (wt N p) (Ioc l b)

def fixedStore (N s : ℕ) (w p : Bool) : Tables :=
  let L := balanced N
  ⟨fun b => directBlock N s w p L.top 0 b,
   fun b => directBlock N s w p L.mid (b/L.top*L.top) b,
   fun b => directBlock N s w p L.leaf (b/L.mid*L.mid) b,
   fun e => segment (targetRow N s w p) (start L.leaf e) e⟩

theorem fixedRead (hN : 2 ≤ N) (s : ℕ) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    Tree.read (balanced N) (fixedStore N s w p) e =
    Tree.read (balanced N) (store N s w p (uniformPlan N)) e := by
  let L := balanced N
  have ht := lengths hN
  have hm := (Nat.le_of_dvd L.topPos L.divides').trans ht
  have hl := (Nat.le_of_dvd L.midPos L.divides).trans hm
  simp only [Tree.read,fixedStore,store,directBlock]
  rw [uniformEntries hN s L.topPos ht ((startLe _ _).trans he),
      uniformEntries hN s L.midPos hm ((startLe _ _).trans he),
      uniformEntries hN s L.pos hl ((startLe _ _).trans he)]

theorem fixedRange (hN : 2 ≤ N) (s : ℕ) (w p : Bool) {l r : ℕ} (hr : r ≤ N.sqrt) :
    interval (balanced N) (fixedStore N s w p) l r =
    interval (balanced N) (store N s w p (uniformPlan N)) l r := by
  unfold interval
  split
  · rw [fixedRead hN s w p hr,fixedRead hN s w p (show l-1 ≤ N.sqrt by omega)]
  · rfl

def fixedPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (fixedStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (fixedStore N s f p) (max 1 (j-K)) ((j-1)/2))

theorem fixedPairEq (hN : 2 ≤ N) (w : Bool) (hj : j ∈ keys N s) :
    fixedPair N s w j = evaluate N s (uniformPlan N) w j := by
  have he := (mem_Ico.mp (mem_filter.mp hj).1).2
  unfold fixedPair evaluate
  dsimp only
  congr 1
  · funext f p
    split
    · exact fixedRange hN s f p (by omega)
    · rfl
  · funext f p
    exact fixedRange hN s f p (by omega)

def fixedLayer (N s : ℕ) (w : Bool) := ∑ j ∈ keys N s, fixedPair N s w j
def fixedInput (N s : ℕ) := pack (fixedLayer N s false) (fixedLayer N s true)
def fixedCount (N n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (fixedInput N)) n else 0

theorem fixedCountCorrect {n : ℕ} (hn : n ≤ N) :
    fixedCount N n = ((rectangles n).card : ℤ) := by
  rw [← uniformCount hn,fixedCount,cellCount]
  split
  · rename_i h
    have hh : fixedInput N = input N (uniformPlan N) := by
      funext t
      have he (w : Bool) : fixedLayer N t w = layer N t (uniformPlan N) w :=
        sum_congr rfl (fun _ hi => fixedPairEq h w hi)
      rw [fixedInput,input,he,he]
    rw [hh]
  · rfl
#print axioms fixedCountCorrect

def address (N s : ℕ) (J : ℝ) := ⌊(s:ℝ)/grid N*J⌋
theorem addressRange (hs : s < grid N) {J : ℕ} (hj : 0 < J) :
    0 ≤ address N s J ∧ address N s J < J := by
  have hm : 0 < grid N := by omega
  have hu : (s:ℝ)/grid N < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hs)
  unfold address
  refine ⟨Int.floor_nonneg.mpr (by positivity),Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_of_lt_one_left (by positivity) hu

theorem samePolynomial {t : ℕ} {J : ℝ} (hj : 0 < J)
    (he : address N s J = address N t J) (H : ℝ) (w p : Bool) (S : Finset ℕ) :
    polyPart N s J w (wt N p) (farSet N s J H S) =
    polyPart N t J w (wt N p) (farSet N t J H S) := by
  have hc (b : ℕ) : centerB N s b J = centerB N t b J := by
    unfold address at he
    rw [sharedCenter N s b J hj, sharedCenter N t b J hj,he]
  have ha (b : ℕ) : offsetB N s b J = offsetB N t b J := by rw [offsetB,offsetB,hc]
  have hf : farSet N s J H S = farSet N t J H S := by simp only [farSet,ha]
  have hh : cell N s J w = cell N t J w := by funext b; rw [cell,cell,ha]
  rw [hf,polyPart,polyPart,hh]
end Rectangles.Analysis.Far
