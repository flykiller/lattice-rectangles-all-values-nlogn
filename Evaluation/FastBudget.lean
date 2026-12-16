import FastMachine

noncomputable section
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Poles Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N d : ℕ}

def hits (N : ℕ) :=
  ∑ ord : Bool, ∑ w : Bool, ∑ d ∈ Ico 1 (4*N.sqrt),
    (gather d (Sparse.support N.sqrt d)
      (part (Memo.build N) N d ord w constantPart)
      (part (Memo.build N) N d ord w variablePart)).ticks

theorem hitsEq (N : ℕ) : hits N = updates N := by
  apply sum_congr rfl
  intro ord _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro d hd
  exact (gatherSpec _ _ _ _).2.1.trans (binsSpec N (mem_Ico.mp hd).1 ord w).2.1.symm

def rowCells (N : ℕ) :=
  ∑ ord : Bool, ∑ w : Bool, ∑ d ∈ Ico 1 (4*N.sqrt),
    ((shelf (Memo.build N) N ord w).getD d empty).values.size

theorem rowCellsEq (N : ℕ) : rowCells N = slots N := by
  apply sum_congr rfl
  intro ord _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  rw [readBankEq hd,(binsSpec N hl ord w).1]
  simp only [shelf,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,Option.getD_some,
    ite_eq_right (show d ≠ 0 by omega),row,Array.size_ofFn]

def blockLength (d : ℕ) := ((factors d).map fun e => (unitList e).length).sum

theorem blockLengthEq (hd : 0 < d) : blockLength d = d-1 := by
  rw [blockLength,← List.sum_toFinset _ (show (factors d).Nodup from List.nodup_range.filter _),
    factorsEq hd,← unitMass d]
  apply sum_congr rfl
  intro e he
  have hh := (mem_filter.mp he).2
  rw [← unitsEq (show 0 < e by omega),List.toFinset_card_of_nodup (unitNodup _)]

-- A batch has one input vector for each denominator/divisor pair.
def blockInputs (N : ℕ) := 4 * ∑ d ∈ Ico 1 (4*N.sqrt), blockLength d

theorem blockInputsBound (N : ℕ) : blockInputs N ≤ 64*N := by
  refine le_trans (b := 4 * ∑ _d ∈ Ico 1 (4*N.sqrt), 4*N.sqrt)
    (Nat.mul_le_mul_left 4 (sum_le_sum ?_)) ?_
  · intro d hd
    rw [blockLengthEq (mem_Ico.mp hd).1]
    exact (Nat.sub_le d _).trans (mem_Ico.mp hd).2.le
  · rw [sum_const,Nat.card_Ico,smul_eq_mul]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans ?_
    exact (show 4*(4*N.sqrt*(4*N.sqrt)) = 64*(N.sqrt*N.sqrt) by ring).le.trans
      (Nat.mul_le_mul_left _ (Nat.sqrt_le N))

def reads (N : ℕ) :=
  4 * ∑ d ∈ Ico 1 (4*N.sqrt), (unitList d).length * (factors d).length

theorem readsEq (N : ℕ) : reads N = 4 * distribution N.sqrt := by
  unfold reads distribution
  congr 1
  apply sum_congr rfl
  intro d hd
  have hl := (mem_Ico.mp hd).1
  rw [← unitsEq hl,← factorsEq hl,List.toFinset_card_of_nodup (unitNodup _),
    List.toFinset_card_of_nodup (show (factors d).Nodup from List.nodup_range.filter _)]

theorem indexed (hn : 2 ≤ N) :
    ((hits N + reads N : ℕ) : ℝ) ≤ 1024*N*Real.log N := by
  have hh : hits N = 4*scans N.sqrt := by
    have hu (ord w : Bool) : ∑ d ∈ Ico 1 (4*N.sqrt), (bins N d ord w).ticks = scans N.sqrt := by
      apply sum_congr rfl
      intro d hd
      have hl := (mem_Ico.mp hd).1
      rw [(binsSpec N hl ord w).2.1,← Sparse.supportEq _ hl,
        List.toFinset_card_of_nodup (Sparse.nodup _ _)]
    rw [hitsEq,updates]
    simp only [hu,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
    ring
  rw [hh,readsEq,← mul_add,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (scanPrefix hn) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

-- Partial accounting only. This does not charge the arithmetic inside convolveAt
-- or the generation of the correction samples.
theorem result (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    ((hits N + reads N : ℕ) : ℝ) ≤ 1024*N*Real.log N ∧
    blockInputs N ≤ 64*N ∧
    jobs N (make N) + Sweep.indexWork N + Memo.planeVisits N ≤ 89782*N*(precision N+1) ∧
    cells N (make N) + rowCells N + Memo.storage N + Sweep.indexCells N ≤ 2951*N+130 := by
  obtain ⟨hj,hc⟩ := costs hn (ready hn)
  obtain ⟨hs,hi⟩ := Sweep.bounds hn
  refine ⟨(correct N).1,(correct N).2,indexed hn,blockInputsBound N,?_,?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add hj hs) (Memo.visitsBound hn)).trans_eq (by ring)
  · rw [rowCellsEq]
    have := Memo.storageBound hn
    have := slotsBound N
    omega

end Rectangles.Analysis.Digits.Fast.Machine
