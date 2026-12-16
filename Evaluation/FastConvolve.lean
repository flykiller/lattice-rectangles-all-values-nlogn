import FastRows

namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def factors (d : ℕ) := (List.range (d+1)).filter (fun e => decide (1 < e ∧ e ∣ d))

def coeffs (N : ℕ) (ord w : Bool) :=
  Array.ofFn fun e : Fin (4*N.sqrt) =>
    Array.ofFn fun v : Fin e.val =>
      if 1 < e.val ∧ v.val.Coprime e.val then
        let z := phase e.val (v.val*1)
        Cached.save (magnitude N) (if w && !ord then momentAt (2*e.val) z else geomAt (2*e.val) z)
      else num 0

def kernel (c : Array (Array Code)) {e : ℕ} (u : U e) :=
  (c.getD e #[]).getD (u : ZMod e).val (num 0)

def lower (e : ℕ) {d : ℕ} (u : U d) : U e :=
  let v := (u : ZMod d).val
  if h : Nat.Coprime v e then ZMod.unitOfCoprime v h else 1

def convolveAt (a : Row) (c : Array (Array Code)) {d : ℕ} (u : U d) (e : ℕ) :=
  let r := lower e u
  combine (unitList e) fun v =>
    mul (atKey a (d/e * (v⁻¹ : U e).val.val)) (kernel c (v⁻¹*r))

def valueAt (b : Array Row) (c : Array (Array Code)) {d : ℕ} (u : U d) :=
  let a := b.getD d empty
  add a.head (combine (factors d) (convolveAt a c u))

noncomputable section
open scoped Classical
variable {N d e : ℕ}

theorem factorsEq (hd : 0 < d) : (factors d).toFinset = divisors d := by
  ext i
  simp only [factors,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,
    divisors,mem_filter,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2.2,hd.ne'⟩,h.2.1⟩,
    fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hd h.1.1),h.2,h.1.1⟩⟩

theorem unitsEq (he : 0 < e) : (unitList e).toFinset = units e := by
  ext u
  exact ⟨fun _ => memUnits he u,fun _ => List.mem_toFinset.mpr (unitAll he u)⟩

theorem kernelGood (ord w : Bool) (he : 1 < e) (hu : e < 4*N.sqrt) (u : U e) :
    Good (kernel (coeffs N ord w) u) (partner ord w (primitivePhase u)) := by
  have hp : 0 < e := by omega
  have hv : (u : ZMod e).val < e := valBound hp u
  have hc : Nat.Coprime (u : ZMod e).val e := valCoprime u
  simp only [kernel,coeffs,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,dite_eq_left hv,
    Option.getD_some,ite_eq_left (And.intro he hc)]
  apply Cached.saveGood
  have hy : ¬ e ∣ 1 := fun h => not_le_of_gt he (Nat.le_of_dvd Nat.one_pos h)
  obtain ⟨hg,hm⟩ := kernels hp hy u
  rw [pow_one] at hg hm
  unfold partner
  split
  · exact hm
  · exact hg

theorem convolveGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool)
    (u : U d) (he : e ∈ divisors d) :
    Good (convolveAt ((shelf (Memo.build N) N ord w).getD d empty) (coeffs N ord w) u e)
      (Poles.block d e (Poles.bucket ord N.sqrt (weights N) w d) (partner ord w) u) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  have hp := (mem_filter.mp he).2
  have hb : e < 4*N.sqrt :=
    lt_of_le_of_lt (Nat.le_of_dvd hl (Nat.mem_divisors.mp (mem_filter.mp he).1).1) hu
  unfold convolveAt Poles.block convolve
  apply summed (unitNodup _) (unitsEq (by omega))
  intro v _
  exact ((shelfGood hn hd ord w).values _ (mem_Ico.mp (liftFacts he v⁻¹).1).2).product
    (kernelGood ord w hp hb (v⁻¹ * restrictUnit e u))

theorem valueGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) (u : U d) :
    Good (valueAt (shelf (Memo.build N) N ord w) (coeffs N ord w) u)
      (convolutionValue ord N.sqrt (weights N) w d u) := by
  unfold valueAt convolutionValue
  apply (shelfGood hn hd ord w).head.plus
  exact summed (List.nodup_range.filter _) (factorsEq (mem_Ico.mp hd).1)
    (fun _ he => convolveGood hn hd ord w u he)

end
end Rectangles.Analysis.Digits.Fast.Machine
