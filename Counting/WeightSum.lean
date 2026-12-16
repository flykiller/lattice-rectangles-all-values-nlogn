import WeightTable

namespace Rectangles.Analysis.WindowDigits
open Window Polynomial Finset Line Line.Fixed
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def traceArray (N H : ℕ) :=
  let K := N.sqrt
  let A := power K (2^H) (sine N H) (K-1)
  Array.ofFn fun k : Fin K => get A 0 0 k.val + get A 1 1 k.val

def total (K : ℕ) (v : Array ℤ) := ((List.range K).map (fun i => v.getD i 0)).sum

def outputBits (N B : ℕ) := B+precision N+6
def build (N B : ℕ) :=
  let v := traceArray N (outputBits N B)
  let d := total N.sqrt v
  Array.ofFn fun i : Fin N.sqrt => nearest (v.getD i.val 0 * (2:ℤ)^B) d

noncomputable section
variable {N H i : ℕ}

def divisor (N H : ℕ) :=
  (2:ℝ)^H * ((tr (tau N) (order N)).eval 1 / (1+tau N)^order N)

theorem divisorLower (hn : 2 ≤ N) (H : ℕ) : (2:ℝ)^H ≤ divisor N H := by
  obtain ⟨hl,hu⟩ := Set.mem_Icc.mp (tauRange hn)
  unfold divisor
  rw [atOne]
  apply le_mul_of_one_le_right (by positivity)
  rw [one_le_div (by positivity)]
  exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)

theorem diagBound (hn : 2 ≤ N) (H : ℕ) (hi : i < N.sqrt) :
    |(↑((traceArray N H).getD i 0):ℝ) - divisor N H*weights N i| ≤ 4*N.sqrt := by
  obtain ⟨hu,hs⟩ := sineBound hn H
  have ht := (Set.mem_Icc.mp (tauRange hn)).1
  have he : |(sine N H:ℝ) - (↑((2:ℤ)^H):ℝ)*tau N| ≤ 1 := by push_cast; exact hs
  let A := power N.sqrt (2^H) (sine N H) (order N)
  have hc : (traceArray N H).getD i 0 = get A 0 0 i + get A 1 1 i := by
    simp [traceArray,A,order,Array.getD_eq_getD_getElem?,hi]
  have h (j : Fin 2) : |(get A j j i:ℝ)-2^H*entry (tau N) (order N) j j i| ≤ 2*(order N:ℝ) := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using
      (powerGood (by positivity) hu ht he (order N) j j hi).2.2
  have hm : divisor N H * weights N i =
      2^H*entry (tau N) (order N) 0 0 i + 2^H*entry (tau N) (order N) 1 1 i := by
    have hz := (normalizer ht (order N)).ne'
    change divisor N H * weight (tau N) (order N) i = _
    rw [divisor,weight,entry,entry]
    field_simp [hz]
    simp only [tr,Matrix.trace_fin_two,coeff_add]
  rw [hc,Int.cast_add,hm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans ?_)
  have : (order N:ℝ) ≤ N.sqrt := by exact_mod_cast (show order N ≤ N.sqrt from Nat.sub_le _ _)
  linarith

theorem totalEq (K : ℕ) (v : Array ℤ) :
    total K v = ∑ i ∈ range K, v.getD i 0 := by
  have h : (List.range K).toFinset = range K := by ext; simp
  rw [← h,List.sum_toFinset _ List.nodup_range,total]

theorem totalBound (hn : 2 ≤ N) (H : ℕ) :
    |(total N.sqrt (traceArray N H):ℝ) - divisor N H| ≤ 4*N := by
  have hw := (actualWeights N (by omega)).2
  rw [totalEq,Int.cast_sum,show divisor N H = ∑ i ∈ range N.sqrt, divisor N H * weights N i by
    rw [← mul_sum,hw,mul_one],← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun i hi => diagBound hn H (mem_range.mp hi))).trans ?_
  rw [card_range,nsmul_eq_mul]
  have hs : (N.sqrt:ℝ)*N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
  linarith

end
end Rectangles.Analysis.WindowDigits
