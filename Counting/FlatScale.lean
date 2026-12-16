import FlatRead
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

def suitable (N m : ℕ) :=
  (uniformPlan N m).H ≤ 1/(1024*growthR N) ∧ (N.sqrt:ℝ)*depth N ≤ 1/(56*growthR N)

theorem lowDepth (hn : 2^32 ≤ N) : (N.sqrt:ℝ)*depth N ≤ 1/(56*growthR N) := by
  have hN : 2 ≤ N := by omega
  have hk : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hg : 0 < grid N := by have := (gridBounds _ hN).1; omega
  have hr : 0 < growthR N := by unfold growthR; positivity
  have hb : ((2:ℝ)*precision N+69)*10*56*growthR N ≤ 21*N.sqrt := by
    rw [← radEq]
    suffices h : (2*precision N+69)*10*56*rad N ≤ 21*N.sqrt by exact_mod_cast h
    by_cases h : 2^40 ≤ N
    · linarith only [(largeScaleFacts h).2.2,Nat.zero_le N.sqrt]
    by_cases hx : N = 2^40-1
    · have hp : precision N ≤ 41 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
      have ht : rad N ≤ 32 := Nat.pow_le_pow_right (by decide)
        (show (precision N+9)/10 ≤ 5 by omega)
      have hs : 2^19 ≤ N.sqrt := by by_contra! hh; rw [Nat.sqrt_lt] at hh; omega
      have := Nat.mul_le_mul (by omega : (2*precision N+69)*10*56 ≤ 151*10*56) ht
      omega
    have hp : precision N ≤ 40 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have ht : rad N ≤ 16 := Nat.pow_le_pow_right (by decide)
      (show (precision N+9)/10 ≤ 4 by omega)
    have hs : 2^16 ≤ N.sqrt := by by_contra! hh; rw [Nat.sqrt_lt] at hh; omega
    have := Nat.mul_le_mul (by omega : (2*precision N+69)*10*56 ≤ 149*10*56) ht
    omega
  have hc : 3*(N.sqrt:ℝ)^2 ≤ 2*grid N := by
    exact_mod_cast (show 3*N.sqrt^2 ≤ 2*grid N by rw [sq]; linarith [Nat.sqrt_le N,(gridBounds _ hN).2.2])
  rw [depth,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul_of_nonneg_right (show 2*π ≤ 63/10 by linarith [pi_lt_d4])
    (show 0 ≤ (N.sqrt:ℝ)*(2*precision N+69)*56*growthR N by positivity)
  linarith only [hu,hc,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) N.sqrt),
    Nat.cast_nonneg (α:=ℝ) (grid N)]

def ready (N : ℕ) := baseScale N ≤ 2*N.sqrt ∧ (N.sqrt:ℝ)*depth N ≤ 1/(56*growthR N)

theorem readyFrom (hn : 2^32 ≤ N) : ready N := ⟨(scaleFacts hn).1,lowDepth hn⟩

theorem suitableFrom (hg : ready N) (hm : baseScale N ≤ m) : suitable N m := by
  have hx : 0 < growthR N := by unfold growthR; positivity
  have hy : 512*growthR N^2 ≤ (m:ℝ) := by rw [← radEq]; exact_mod_cast hm
  have hp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hy
  refine ⟨?_,hg.2⟩
  unfold uniformPlan
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem suitableBox (hg : suitable N m) (hr : r ≤ N.sqrt)
    (hlen : r-l ≤ 2*rad N*m) (hf : ¬ flatTile N s m l r) : enabled N s m l r := by
  unfold flatTile at hf
  dsimp only at hf
  push Not at hf
  refine ⟨Nat.pos_of_ne_zero hf.1,Nat.pos_of_ne_zero hf.2,hlen,?_⟩
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have hp := mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ N.sqrt by exact_mod_cast hr) hd
  have hh : 0 ≤ (uniformPlan N m).H := by unfold uniformPlan; dsimp; unfold growthR; positivity
  have hx : 0 < growthR N := by unfold growthR; positivity
  have he : 1/(16*growthR N) = 1/(56*growthR N)+(320/7)*(1/(1024*growthR N)) := by field_simp; ring
  linarith only [hg.1,hg.2,he,hp,mul_le_mul_of_nonneg_left
    (show 2*π ≤ 63/10 by linarith [pi_lt_d4]) hh,hh]

end Rectangles.Analysis.Line
