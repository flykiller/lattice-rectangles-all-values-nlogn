import ScaleLimit
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

def decayZ (N : ℕ) := ((precision N:ℝ)+1)/(growthR N)^2

theorem decaySmall (N : ℕ) : 0 < decayZ N ∧ decayZ N ≤ 11 := by
  let d := (precision N+9)/10
  have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have he : precision N+1 ≤ 11*rad N^2 := by
    have hu : 2^d ≤ (2^d)^2 := by nlinarith
    change precision N+1 ≤ 11*(2^d)^2
    have hh : precision N ≤ 10*d := by unfold d; omega
    omega
  unfold decayZ
  rw [← radEq]
  have hr : 0 < rad N := by unfold rad; positivity
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast he)⟩

theorem windowSmall (hN : 2 ≤ N) (hm : m ≤ ceilingScale N) :
    windowZ N m ≤ 128*N.sqrt := by
  have hc := hm.trans (capBound N)
  have he : m ≤ max (balanced N).top (baseScale N) := hm.trans (min_le_right _ _)
  rcases le_max_iff.mp he with htop | hbase
  case inr =>
    rw [windowZ,← radEq]
    exact_mod_cast scaleWindow hc hbase
  let q := Nat.clog 2 N.sqrt
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 2^q ≤ 2*N.sqrt := by
    by_cases h : 2 ≤ N.sqrt
    · exact (Spread.padBounds h).2.le
    · unfold q; rw [show N.sqrt = 1 by omega,Nat.clog_one_right]; decide
  have hp : precision N ≤ 2*q+3 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide) _
    rw [pow_add,mul_comm 2 q,pow_mul]
    have hu : N.sqrt < N.sqrt+1 := Nat.lt_succ_self _
    rw [Nat.sqrt_lt] at hu
    nlinarith [Nat.pow_le_pow_left ht 2]
  have h : rad N * m ≤ 8*N.sqrt := by
    apply (Nat.mul_le_mul_left (rad N) htop).trans
    change 2^((precision N+9)/10)*2^(4*q/5) ≤ _
    rw [← pow_add]
    refine (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (show (precision N+9)/10+4*q/5 ≤ q+2 by omega)).trans ?_
    rw [pow_add]; omega
  rw [windowZ,← radEq]
  exact_mod_cast (show 2*rad N*m ≤ 128*N.sqrt by linarith)

/-- Past the first six dyadic ranges the largest window is within eight cutoff lengths. -/
theorem shortWindow (hp : 60 < precision N) (hm : m ≤ ceilingScale N) :
    windowZ N m ≤ 8*N.sqrt := by
  have hN : 2 ≤ N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega : N+2 ≤ 2^2)
    unfold precision at hp; omega
  have he : m ≤ max (balanced N).top (baseScale N) := hm.trans (min_le_right _ _)
  rcases le_max_iff.mp he with htop | hbase
  swap
  · let d := (precision N+9)/10
    have hd : 7 ≤ d := by unfold d; omega
    have hk : 2^(5*d-6) ≤ N.sqrt := by
      by_contra! hx
      rw [Nat.sqrt_lt,← pow_add] at hx
      have hh : N+2 ≤ 2^(10*d-10) := by
        have ha := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show (5*d-6)+(5*d-6)+1 ≤ 10*d-10 by omega)
        rw [pow_succ] at ha
        omega
      have : precision N ≤ 10*d-10 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
      unfold d at this hd
      omega
    rw [windowZ,← radEq]
    suffices 2*rad N*m ≤ 8*N.sqrt by exact_mod_cast this
    refine (Nat.mul_le_mul_left _ hbase).trans (le_trans ?_ (Nat.mul_le_mul_left 8 hk))
    change 2^1*2^d*(2^9*(2^d)^2) ≤ 2^3*2^(5*d-6)
    rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let q := Nat.clog 2 N.sqrt
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : 2^q ≤ 2*N.sqrt := by
    by_cases h : 2 ≤ N.sqrt
    · exact (Spread.padBounds h).2.le
    · unfold q; rw [show N.sqrt = 1 by omega,Nat.clog_one_right]; decide
  have hp : precision N ≤ 2*q+3 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide) _
    rw [pow_add,mul_comm 2 q,pow_mul]
    have hu : N.sqrt < N.sqrt+1 := Nat.lt_succ_self _
    rw [Nat.sqrt_lt] at hu
    nlinarith [Nat.pow_le_pow_left ht 2]
  have h : rad N * m ≤ 4*N.sqrt := by
    apply (Nat.mul_le_mul_left (rad N) htop).trans
    change 2^((precision N+9)/10)*2^(4*q/5) ≤ _
    rw [← pow_add]
    refine (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (show (precision N+9)/10+4*q/5 ≤ q+1 by omega)).trans ?_
    rw [pow_add]; omega
  rw [windowZ,← radEq]
  exact_mod_cast (show 2*rad N*m ≤ 8*N.sqrt by linarith)


theorem smallDecayFloor (hs : precision N ≤ 60) : 1 ≤ 80*decayZ N := by
  let d := (precision N+9)/10
  have hu : d ≤ 6 := by unfold d; omega
  have hh : 10*d ≤ precision N+9 := by unfold d; omega
  have he : rad N^2 ≤ 80*(precision N+1) := by
    change (2^d)^2 ≤ _
    interval_cases d <;> norm_num at * <;> omega
  rw [decayZ,← radEq,← mul_div_assoc,le_div_iff₀ (by unfold rad; positivity),one_mul]
  exact_mod_cast he

theorem largeDecayCeil (hp : 60 < precision N) : 13*decayZ N ≤ 1 := by
  let d := (precision N+9)/10
  have hd : 7 ≤ d := by unfold d; omega
  have hr : 2*d ≤ 2^d := by
    have ht := Nat.lt_two_pow_self (n:=d-1)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ d),pow_succ]
    omega
  have he : 13*(precision N+1) ≤ rad N^2 := by
    have hh : precision N ≤ 10*d := by unfold d; omega
    change _ ≤ (2^d)^2
    rw [sq]
    exact le_trans (by omega : 13*(precision N+1) ≤ 128*2^d)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd))
  rw [decayZ,← radEq,← mul_div_assoc,div_le_iff₀ (by unfold rad; positivity),one_mul]
  exact_mod_cast he

theorem squareDepth (N : ℕ) :
    (N.sqrt:ℝ)^2*depth N ≤ (precision N:ℝ)+33 := by
  have hg : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  have hk : 3*(N.sqrt:ℝ)^2 ≤ 2*grid N := by
    exact_mod_cast (Nat.mul_le_mul_left 3 (Nat.sqrt_le' N)).trans (gridAll N).2.le
  rw [depth,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : 2*π*(2*((precision N:ℝ)+32)+5) ≤ (27/2)*((precision N:ℝ)+33) := by
    have hf := mul_le_mul_of_nonneg_right (show 2*π ≤ 44/7 by linarith [pi_lt_d4])
      (show 0 ≤ 2*((precision N:ℝ)+32)+5 by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (precision N)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (N.sqrt:ℝ)),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ (precision N:ℝ)+33 by positivity)]

theorem globalDepth (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N) :
    (N.sqrt:ℝ)*depth N ≤ 86*(uniformPlan N m).H := by
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have hk : (m:ℝ) ≤ 2*N.sqrt := by exact_mod_cast ht.trans (capBound N)
  have he : 2*((precision N:ℝ)+33) ≤ 43*growthR N := by
    rw [← radEq]
    have h : precision N ≤ 10*((precision N+9)/10) := by omega
    have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
    have hh : (precision N+9)/10 < rad N := Nat.lt_two_pow_self
    exact_mod_cast (show 2*(precision N+33) ≤ 43*rad N by omega)
  change _ ≤ 86*(growthR N/(2*(m:ℝ)))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (N.sqrt:ℝ)*depth N by positivity),
    squareDepth N,he,Nat.cast_nonneg (α:=ℝ) N.sqrt]

theorem depthWindow (hp : 60 < precision N) (hm : 0 < m) (ht : m ≤ ceilingScale N) :
    (N.sqrt:ℝ)*depth N ≤ 13*decayZ N*(uniformPlan N m).H := by
  have h := shortWindow hp ht
  have hr : 0 < growthR N := by unfold growthR; positivity
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have hb : (60:ℝ) < precision N := by exact_mod_cast hp
  have hh : 13*decayZ N*(uniformPlan N m).H * windowZ N m = 13*((precision N:ℝ)+1) := by
    unfold decayZ uniformPlan windowZ; dsimp only; field_simp
  apply le_of_mul_le_mul_right _ (show 0 < windowZ N m by unfold windowZ; positivity)
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (N.sqrt:ℝ)*depth N by positivity),squareDepth N,hb]

end Rectangles.Analysis.Line
