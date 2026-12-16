import FrontCost

namespace Rectangles.Analysis.Spread.TwoPass
open Finset Line
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

-- The two passes use the same recurrence with different starting arguments.
def advance (a d : ℤ) (i : ℕ) (z : ℤ) :=
  z * (a - i*d) / ((i+1:ℕ)*d)

def digitsAt (B : ℕ) (a d : ℤ) : ℕ → ℤ
  | 0 => 2^B
  | i+1 => advance a d i (digitsAt B a d i)

def buildPair (B t : ℕ) (p d : ℤ) :=
  (Line.scan ((2:ℤ)^B) (advance (p+(t-1:ℤ)*d) d) (2*t-1),
   Line.scan ((2:ℤ)^B) (advance (t*d-p) d) (2*t-1))

def atIndex (B t : ℕ) (T : Array ℤ × Array ℤ) (k : ℤ) : ℤ :=
  T.1.getD (k+t-1).toNat (2^B) * T.2.getD ((t:ℤ)-k).toNat (2^B)

noncomputable section
variable {t m i B : ℕ} {k a d p : ℤ} {x y : ℝ}

def falling (y : ℝ) (i : ℕ) := ∏ j ∈ range i, (y-j)/(↑(j+1:ℕ):ℝ)
def value (B : ℕ) (z : ℤ) : ℝ := (z:ℝ) / 2^B

-- Reversing the denominators uses no division by a numerator.
theorem reverseFactors (y : ℝ) (n : ℕ) :
    falling y n = ∏ j ∈ range n, (y-j)/((n:ℝ)-j) := by
  rw [falling,prod_div_distrib,prod_div_distrib]
  congr 1
  refine prod_bij (fun j _ => n-1-j) ?_ ?_ ?_ ?_
  · simp only [mem_range]; intros; omega
  · simp only [mem_range]; intros; omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨n-1-j,mem_range.mpr (by omega),by omega⟩
  · intro j hj
    have := mem_range.mp hj
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show j+1+(n-1-j) = n by omega)

theorem splitWeight (hk : k ∈ nodes t) (x : ℝ) :
    weight (nodes t) atNode x k =
    falling (x+t-1) (k+t-1).toNat * falling (t-x) ((t:ℤ)-k).toNat := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  let L := Ico (1-(t:ℤ)) k
  let R := Ioc k (t:ℤ)
  have he : (nodes t).erase k = L ∪ R := by
    ext z
    simp only [nodes,L,R,mem_erase,mem_Icc,mem_union,mem_Ico,mem_Ioc]
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro j h g
    exact (mem_Ico.mp h).2.asymm (mem_Ioc.mp g).1
  have hL : (↑(k+t-1).toNat:ℝ) = (k:ℝ)+t-1 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hR : (↑((t:ℤ)-k).toNat:ℝ) = (t:ℝ)-k := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [weight,Lagrange.basis,Polynomial.eval_prod,he,prod_union hd,
      reverseFactors,reverseFactors]
  simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X,atNode,← div_eq_inv_mul,hL,hR]
  symm
  apply congrArg₂ (· * ·)
  · refine prod_bij (fun j _ => 1-(t:ℤ)+j) ?_ ?_ ?_ ?_
    · simp only [L,mem_range,mem_Ico]; intros; omega
    · simp only [mem_range]; intros; omega
    · intro z hz
      obtain ⟨_,_⟩ := mem_Ico.mp hz
      exact ⟨(z+t-1).toNat,mem_range.mpr (by omega),by omega⟩
    · intro j _
      push_cast
      congr 1 <;> ring
  · refine prod_bij (fun j _ => (t:ℤ)-j) ?_ ?_ ?_ ?_
    · simp only [R,mem_range,mem_Ioc]; intros; omega
    · simp only [mem_range]; intros; omega
    · intro z hz
      obtain ⟨_,_⟩ := mem_Ioc.mp hz
      exact ⟨((t:ℤ)-z).toNat,mem_range.mpr (by omega),by omega⟩
    · intro j _
      push_cast
      rw [← neg_div_neg_eq (x-((t:ℝ)-j)) ((k:ℝ)-((t:ℝ)-j))]
      congr 1 <;> ring

theorem readPair (hk : k ∈ nodes t) (B : ℕ) (p d : ℤ) :
    value (B+B) (atIndex B t (buildPair B t p d) k) =
    value B (digitsAt B (p+(t-1:ℤ)*d) d (k+t-1).toNat) *
    value B (digitsAt B (t*d-p) d ((t:ℤ)-k).toNat) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  have h (z : ℤ) (j : ℕ) (hj : j ≤ 2*t-1) :
      (Line.scan ((2:ℤ)^B) (advance z d) (2*t-1)).getD j (2^B) =
      digitsAt B z d j :=
    Line.scanEq _ _ (digitsAt B z d) rfl (fun _ => rfl) hj
  simp only [atIndex,buildPair,h _ (k+t-1).toNat (by omega),
    h _ ((t:ℤ)-k).toNat (by omega),value,Int.cast_mul,pow_add]
  ring

end
end Rectangles.Analysis.Spread.TwoPass
