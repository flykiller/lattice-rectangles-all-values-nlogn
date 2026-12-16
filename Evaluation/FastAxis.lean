import FastCyclic

namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def cap (n : ℕ) (f : ℕ → Code) := ((List.range n).map fun i => (f i).bound).sum

def weightAxis {e : ℕ} (a : U e) (d : ℕ) (r : Row) (i : ℕ) :=
  atKey r (d/e * ((a^i)⁻¹ : U e).val.val)

def kernelAxis {e : ℕ} (a : U e) (c : Array (Array Code)) (i : ℕ) :=
  kernel c (a^i)

def batch {e : ℕ} (a : U e) (n d b : ℕ) (r : Row) (c : Array (Array Code)) :=
  let f := weightAxis a d r
  let g := kernelAxis a c
  cyclic n (cap n f) (cap n g) b f g

noncomputable section
open scoped Classical
variable {N d e n k : ℕ} {a : U e}

theorem asSignal {f : ℕ → Code} {x : ℕ → ℂ} (h : ∀ i < n, Good (f i) (x i)) :
    Signal n (cap n f) f x := by
  refine ⟨h,fun i hi => (h i hi).bounded.trans ?_⟩
  have hh : (f i).bound ≤ cap n f := by
    rw [cap,← List.sum_toFinset _ List.nodup_range]
    exact single_le_sum (f:=fun i => (f i).bound) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr (List.mem_range.mpr hi))
  exact (Nat.cast_le.mpr hh).trans (le_add_of_nonneg_right zero_le_one)

theorem batchGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (h : Cycle e n a) (ord w : Bool) (b : ℕ) (u : U d) (hk : k < n)
    (hu : a^k = restrictUnit e u) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    ‖unpack b (load (batch a n d b r c).data k) -
      Poles.block d e (Poles.bucket ord N.sqrt (weights N) w d) (partner ord w) u‖ ≤ stepSize b := by
  intro r c
  have hp := (mem_filter.mp he).2
  have hpos : 0 < e := by omega
  have hb : e < 4*N.sqrt :=
    lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
      (mem_Ico.mp hd).2
  let X := fun v : U e => Poles.bucket ord N.sqrt (weights N) w d (liftIndex d v⁻¹)
  let Y := fun v : U e => partner ord w (primitivePhase v)
  have hx : ∀ i < n, Good (weightAxis a d r i) (X (a^i)) := by
    intro i _
    exact (shelfGood hn hd ord w).values _ (mem_Ico.mp (liftFacts he (a^i)⁻¹).1).2
  have hy : ∀ i < n, Good (kernelAxis a c i) (Y (a^i)) := by
    intro i _
    exact kernelGood ord w hp hb _
  have hh := unitGood hpos h b (X:=X) (Y:=Y) (asSignal hx) (asSignal hy) hk
  rw [hu] at hh
  exact hh

end
end Rectangles.Analysis.Digits.Fast.Machine
