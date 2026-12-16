import DigitCost
import ScanCost

namespace Rectangles.Analysis.Digits.Sparse
open Poles Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev Key := Bool × Pair
def keys (K d : ℕ) : List Key :=
  [false,true] ×ˢ (List.range' 1 (4*K/d) ×ˢ List.range' 1 (2*K))
def decode (d : ℕ) (x : Key) : Pair :=
  if x.1 then (x.2.1*d-x.2.2,x.2.2) else (x.2.1*d,x.2.2)
def encode (d : ℕ) (p : Pair) : Key :=
  if d ∣ p.1 then (false,p.1/d,p.2) else (true,(p.1+p.2)/d,p.2)
def keep (K d : ℕ) (x : Key) : Bool :=
  let p := decode d x
  decide (0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*K-1 ∧
    (d ∣ p.1 ∨ d ∣ p.1+p.2) ∧ encode d p = x)
def support (K d : ℕ) :=
  ((keys K d).filter (keep K d)).map (decode d)

noncomputable section
variable {K d : ℕ} {x : Key}

theorem memKeys : x ∈ keys K d ↔ x ∈ scanSpace K d := by
  rcases x with ⟨b,i,j⟩
  simp only [keys,List.mem_product,scanSpace,Finset.mem_product,mem_univ,true_and,mem_Icc]
  have hr (x m : ℕ) : x ∈ List.range' 1 m ↔ 1 ≤ x ∧ x ≤ m := by
    rw [List.mem_range']
    constructor
    · rintro ⟨i,hi,he⟩
      omega
    · intro h
      exact ⟨x-1,by omega,by omega⟩
  cases b <;> simp [hr]

theorem kept : keep K d x = true ↔
    decode d x ∈ scanPairs K d ∧ encode d (decode d x) = x := by
  simp only [keep,decide_eq_true_eq,scanPairs,mem_filter,directions,List.mem_toFinset,memPairs]
  tauto

theorem nodup (K d : ℕ) : (support K d).Nodup := by
  apply List.Nodup.map_on
  · intro a ha b hb he
    have h := (kept.mp (List.mem_filter.mp ha).2).2
    rw [he] at h
    exact h.symm.trans (kept.mp (List.mem_filter.mp hb).2).2
  · exact ((show [false,true].Nodup by decide).product
      ((List.nodup_range' 1 (by decide)).product (List.nodup_range' 1 (by decide)))).filter _

theorem supportEq (K : ℕ) (hd : 0 < d) :
    (support K d).toFinset = scanPairs K d := by
  ext p
  rw [List.mem_toFinset,support,List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (kept.mp (List.mem_filter.mp hx).2).1
  · intro hp
    obtain ⟨ha,hb⟩ := scanKeyFacts hd p hp
    change decode d (encode d p) = p at hb
    refine ⟨encode d p,List.mem_filter.mpr ⟨memKeys.mpr ha,kept.mpr ?_⟩,hb⟩
    rw [hb]
    exact ⟨hp,rfl⟩

theorem countKeys (K d : ℕ) : (keys K d).length = 4*K*(4*K/d) := by
  simp only [keys,List.length_product,List.length_cons,List.length_nil,List.length_range']
  ring

def visits (K : ℕ) := ∑ d ∈ range (4*K), (keys K d).length

theorem visitBound (K : ℕ) : visits K ≤ 4*K*(∑ d ∈ Icc 1 (4*K), 4*K/d) := by
  simp only [visits,countKeys,← mul_sum]
  apply Nat.mul_le_mul_left
  rw [← sum_filter_of_ne (p := fun i => 1 ≤ i) (by
    intro i _ h
    by_contra he
    simp [show i = 0 by omega] at h)]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_Icc.mpr ⟨(mem_filter.mp hi).2,(mem_range.mp (mem_filter.mp hi).1).le⟩)
    (fun _ _ _ => Nat.zero_le _)

open Real
theorem logBound {N : ℕ} (hn : 2 ≤ N) :
    (visits N.sqrt : ℝ) ≤ 128*N*log N := by
  let K := N.sqrt
  have hp : 0 < K := Nat.sqrt_pos.mpr (by omega)
  have he : (visits K : ℝ) ≤ 32*(K:ℝ)^2*log (8*K) := by
    refine (Nat.cast_le.mpr (visitBound K)).trans ?_
    rw [Nat.cast_mul]
    have h1 := (floorSum (4*K)).trans
      (mul_le_mul_of_nonneg_left (Counts.harmonicBound (by omega : 0 < 4*K)) (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (4*K))).trans_eq ?_
    push_cast
    rw [show (2:ℝ)*(4*K) = 8*K by ring]
    ring
  have hl : (K:ℝ)^2 ≤ N := by rw [sq]; exact_mod_cast Nat.sqrt_le N
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (K:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have h3 : 8*(K:ℝ) ≤ (N:ℝ)^4 := by
    have hg := pow_le_pow_left₀ (by norm_num) h1 3
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg N),h2]
  have hx := log_le_log (by positivity) h3
  rw [log_pow] at hx
  have h4 : 0 ≤ log (8*(K:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ K := by exact_mod_cast hp
    linarith)
  refine he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 32))
    hx h4 (by positivity)).trans_eq ?_)
  norm_num
  ring
end
end Rectangles.Analysis.Digits.Sparse

