import SharedScale
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real
variable {N : ℕ}

def baseScale (N : ℕ) := 512*rad N^2
def ceilingScale (N : ℕ) := min (2*N.sqrt) (max (balanced N).top (baseScale N))

theorem capBound (N : ℕ) : ceilingScale N ≤ 2*N.sqrt := min_le_left _ _
theorem topBound (hN : 2 ≤ N) : (balanced N).top ≤ ceilingScale N :=
  le_min (lengths hN) (le_max_left _ _)

theorem largeScaleFacts (hN : 2^40 ≤ N) :
    baseScale N ≤ 2*N.sqrt ∧ 2048*rad N^3 ≤ 128*N.sqrt ∧
    (2*precision N+69)*128*rad N ≤ N.sqrt := by
  let d := (precision N+9)/10
  have hp : precision N ≤ 10*d := by unfold d; omega
  have hk : 2^20 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  by_cases h : d ≤ 5
  · have hr : rad N ≤ 32 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h
    unfold baseScale
    have := Nat.pow_le_pow_left hr 2
    have := Nat.pow_le_pow_left hr 3
    have hz := Nat.mul_le_mul (by omega : 2*precision N+69 ≤ 169) hr
    constructor
    · nlinarith [Nat.pow_le_pow_left hr 2]
    · constructor <;> nlinarith
  have hk' : 2^(5*d-6) ≤ N.sqrt := by
    by_contra! hx
    rw [Nat.sqrt_lt,← pow_add] at hx
    have hd : 6 ≤ d := by omega
    have hh : N+2 ≤ 2^(10*d-10) := by
      have ha := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show (5*d-6)+(5*d-6)+1 ≤ 10*d-10 by omega)
      rw [pow_succ] at ha
      omega
    have : precision N ≤ 10*d-10 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
    unfold d at this h
    omega
  have hr : 2*precision N+69 ≤ 4*2^d := by
    have ha : 20*d+69 ≤ 4*2^d := by
      have hd : 6 ≤ d := by omega
      clear_value d
      clear hp hk hk' h
      induction d, hd using Nat.le_induction with
      | base => decide
      | succ d hd ih => rw [pow_succ]; omega
    omega
  change 2^9*(2^d)^2 ≤ 2*N.sqrt ∧ 2^11*(2^d)^3 ≤ 2^7*N.sqrt ∧
    (2*precision N+69)*2^7*2^d ≤ N.sqrt
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left 2 hk')
    rw [← pow_mul,← pow_add,mul_comm 2,← pow_succ]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul_left _ hk')
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans (le_trans ?_ hk')
    change 2^2*2^d*2^7*2^d ≤ _
    rw [← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)

theorem scaleFacts (hN : 2^32 ≤ N) :
    baseScale N ≤ 2*N.sqrt ∧ 2048*rad N^3 ≤ 128*N.sqrt := by
  by_cases hn : 2^40 ≤ N
  · exact ⟨(largeScaleFacts hn).1,(largeScaleFacts hn).2.1⟩
  by_cases hx : N = 2^40-1
  · have hp : precision N ≤ 41 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hr : rad N ≤ 32 := Nat.pow_le_pow_right (by decide)
      (show (precision N+9)/10 ≤ 5 by omega)
    have hk : 2^19 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
    unfold baseScale
    have := Nat.pow_le_pow_left hr 2
    have := Nat.pow_le_pow_left hr 3
    constructor <;> omega
  have hp : precision N ≤ 40 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hr : rad N ≤ 16 := Nat.pow_le_pow_right (by decide)
    (show (precision N+9)/10 ≤ 4 by omega)
  have hk : 2^16 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  unfold baseScale
  have h2 := Nat.pow_le_pow_left hr 2
  have h3 := Nat.pow_le_pow_left hr 3
  constructor <;> omega

theorem scaleWindow {m : ℕ} (h : 2* N.sqrt ≥ m) (hm : m ≤ baseScale N) : 2*rad N*m ≤ 128*N.sqrt := by
  by_cases hn : 2^40 ≤ N
  · unfold baseScale at hm
    linarith only [(largeScaleFacts hn).2.1,Nat.mul_le_mul_left (2*rad N) hm]
  · have hp : precision N ≤ 50 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hr : rad N ≤ 32 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show (precision N+9)/10 ≤ 5 by omega)
    nlinarith
end Rectangles.Analysis.Line
