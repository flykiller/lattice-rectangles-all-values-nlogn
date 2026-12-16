import LineCover
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

theorem levels (N : ℕ) :
    let L := balanced N
    N.sqrt ≤ 2*rad N*L.top ∧ L.top ≤ 2*rad N*L.mid ∧
    L.mid ≤ 2*rad N*L.leaf ∧ L.leaf ≤ 2*(rad N)^2 := by
  let q := Nat.clog 2 N.sqrt
  let d := (precision N+9)/10
  have he : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide) _
  have hp : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hq : q ≤ (precision N+1)/2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hh : N.sqrt^2 ≤ N := by simpa [pow_two] using Nat.sqrt_le N
    have ht := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (show precision N ≤ (precision N+1)/2*2 by omega)
    rw [pow_mul] at ht
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  have hd : q ≤ 5*d := by unfold d; omega
  change N.sqrt ≤ 2*2^d*2^(4*q/5) ∧ 2^(4*q/5) ≤ 2*2^d*2^(3*q/5) ∧
    2^(3*q/5) ≤ 2*2^d*2^(2*q/5) ∧ 2^(2*q/5) ≤ 2*(2^d)^2
  have h (u v : ℕ) (hu : u ≤ d+1+v) : 2^u ≤ 2*2^d*2^v := by
    rw [mul_comm 2 (2^d),← pow_succ,← pow_add]
    exact pow_le_pow_right₀ (by decide) hu
  refine ⟨he.trans (h _ _ (by omega)),h _ _ (by omega),h _ _ (by omega),?_⟩
  rw [← pow_mul,mul_comm 2 (2^(d*2)),← pow_succ]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem areaCost (hm : 0 < m) (hlen : r-l ≤ 2*rad N*m) :
    12*((r:ℝ)-l)*(uniformPlan N m).H ≤ 12*(growthR N)^2 := by
  have hp : 0 < growthR N := by unfold growthR; positivity
  have ht : (r:ℝ) ≤ 2*(rad N:ℝ)*m+l := by exact_mod_cast (show r ≤ 2*rad N*m+l by omega)
  rw [radEq] at ht
  change 12*((r:ℝ)-l)*(growthR N/(2*(m:ℝ))) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hp.le]

theorem geometryRest (hm : 0 < m) (hlen : r-l ≤ 2*rad N*m) :
    ((rest N s m l r).card:ℝ) ≤ 12*(growthR N)^2 ∨
    ∃ row, tryRow (middle N s m) (rest N s m l r) = [row] ∧ support row = rest N s m l r ∧
      ∀ j ≤ row.last, row.base+row.delta*j = tag (middle N s m) (index row j) := by
  by_cases h : ((rest N s m l r).card:ℝ) ≤ 12*(growthR N)^2
  · exact Or.inl h
  have hp : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hn : 1 < (rest N s m l r).card := by
    exact_mod_cast (show (1:ℝ) < (rest N s m l r).card by nlinarith)
  obtain ⟨a,b,c,hx⟩ := extremesExist _ hn
  obtain ⟨δ,hd,hs⟩ := closedRest (card_pos.mp (by omega : 0 < (rest N s m l r).card))
  have hy := hx
  rw [hs] at hy
  rcases stripBox hy with ⟨hsup,hi,ht⟩|⟨B,f,hf,hb,hc⟩
  · rw [← hs] at hsup
    refine Or.inr ⟨_,detectAny hx,hsup,?_⟩
    intro j hj
    let t := middle N s m
    let z := extract t a b c
    let F := fun j : ℕ => t*(index z j:ℝ) - ((z.base+z.delta*j:ℤ):ℝ)
    have he (k : ℕ) : F k = F 0 + (k:ℝ)*(t*z.step-z.delta) := by
      unfold F index
      push_cast
      ring
    have hu (k : ℕ) : -(1/2:ℝ) ≤ t*k - tag t k ∧ t*k - tag t k < 1/2 := by
      unfold tag
      rw [round_eq]
      constructor <;> linarith [Int.floor_le (t*k+1/2),Int.lt_floor_add_one (t*k+1/2)]
    have h0 : -(1/2:ℝ) ≤ F 0 ∧ F 0 < 1/2 := by simpa [F,index,z,extract] using hu a
    have hlast : -(1/2:ℝ) ≤ F z.last ∧ F z.last < 1/2 := by
      unfold F
      change index z z.last = c at hi
      change z.base+z.delta*z.last = tag t c at ht
      rw [hi,ht]
      exact hu c
    have hmid : -(1/2:ℝ) ≤ F j ∧ F j < 1/2 := by
      have hj' : (j:ℝ) ≤ z.last := by exact_mod_cast hj
      rw [he z.last] at hlast
      rw [he j]
      rcases le_total 0 (t*z.step-z.delta) with hh|hh
      · constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hh,mul_le_mul_of_nonneg_right hj' hh]
      · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) j) hh,mul_le_mul_of_nonpos_right hj' hh]
    change z.base+z.delta*j = tag t (index z j)
    unfold tag
    rw [round_eq,eq_comm,Int.floor_eq_iff]
    unfold F at hmid
    constructor <;> linarith
  · have hcard := card_le_card_of_injOn f hb hf
    rw [hs] at h
    have hl := (mem_Icc.mp (mem_filter.mp hy.lo).1)
    have hle : ((l+1:ℕ):ℝ) ≤ r := by exact_mod_cast hl.1.trans hl.2
    have hpos : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; unfold growthR; positivity
    have h1 := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.mpr hle)
    have h2 : ((strip (middle N s m) δ (l+1) r).card:ℝ) ≤ B.card := by exact_mod_cast hcard
    push_cast at h1 hc
    exact False.elim (h (by linarith [areaCost hm hlen]))
end Rectangles.Analysis.Line
