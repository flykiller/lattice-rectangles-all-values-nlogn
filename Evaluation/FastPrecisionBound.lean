import FastChartIndexBound
import FastCatalogBits

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line
variable {N : ℕ}

theorem precisionPos (N : ℕ) : 0 < precision N :=
  Nat.clog_pos (by decide) (by omega)

theorem samplePrecision (n N : ℕ) :
    Catalogue.sampleWidth n N ≤ (2*n+Nat.clog 2 n)*precision N := by
  have hp := precisionPos N
  have hs : (Nat.clog 2 (N+2)+9)/10 ≤ precision N := by unfold precision; omega
  have h : (2*Short.radius N)^n*n ≤ 2^((1+Catalogue.scale N)*n+Nat.clog 2 n) := by
    rw [pow_add, pow_mul, pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have he : 1 + Catalogue.scale N ≤ 2*precision N := by unfold Catalogue.scale; omega
  have hu := Nat.mul_le_mul_right n he
  have ht := Nat.le_mul_of_pos_right (Nat.clog 2 n) hp
  rw [Nat.add_mul (2*n) _ (precision N), Nat.mul_right_comm 2 n]
  exact Nat.add_le_add hu ht

theorem rowPrecision (n N : ℕ) :
    Catalogue.rowWidth n N ≤ (2*n+Nat.clog 2 (2*n)+10)*precision N := by
  have hp := precisionPos N
  have he : 1 + Catalogue.scale N ≤ 2*precision N := by
    unfold Catalogue.scale; unfold precision at hp ⊢; omega
  have hu := Nat.mul_le_mul_right n he
  have ht := Nat.le_mul_of_pos_right (Nat.clog 2 (2*n)) hp
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm 2 n]
  simp only [Catalogue.rowWidth,← show precision N = Nat.clog 2 (N+2) from rfl]
  omega

theorem leafPrecision (hn : 2 ≤ N) (m n : ℕ) :
    Catalogue.leafWidth m n N ≤ (140+m+Nat.clog 2 n)*precision N := by
  have hp := precisionPos N
  have h := coeffLinear hn
  have hf : Nat.clog 2 (leafM N) ≤ precision N := by
    have hg : Nat.clog 2 N.sqrt ≤ precision N :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (sqrtFits le_rfl)
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    change 2^(2*Nat.clog 2 N.sqrt/5) ≤ _
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.le_mul_of_pos_right m hp
  have ht := Nat.le_mul_of_pos_right (Nat.clog 2 n) hp
  rw [Nat.add_mul, Nat.add_mul]
  simp only [Catalogue.leafWidth,← show precision N = Nat.clog 2 (N+2) from rfl]
  omega

def boxFactor (n q : ℕ) := 70 + 2*n + Catalogue.gain n q + 420*(q+n+2)

theorem boxPrecision (n q N : ℕ) :
    Catalogue.width n q N ≤ boxFactor n q * precision N := by
  have hp := precisionPos N
  have he : 1 + Catalogue.scale N ≤ 2*precision N := by
    unfold Catalogue.scale; unfold precision at hp ⊢; omega
  have hv : 2*(64+5*precision N)+2 ≤ 140*precision N := by omega
  have hu := Nat.mul_le_mul_right n he
  have ht := Nat.mul_le_mul_right (q+n+2) hv
  have hg := Nat.le_mul_of_pos_right (Catalogue.gain n q) hp
  unfold boxFactor
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm 2 n,
    Nat.mul_right_comm 420 (q+n+2), Nat.mul_assoc 420]
  rw [Nat.mul_assoc 140] at ht
  simp only [Catalogue.width,← show precision N = Nat.clog 2 (N+2) from rfl]
  omega

/-- All parameters are fixed before the input size. The bound also covers the
    coefficient precision increments used by assemble and prepareAt. -/
def fixedFactor (m n q : ℕ) :=
  151 + m + n + q + (2*n+Nat.clog 2 n) + (2*n+Nat.clog 2 (2*n)+10) +
    (140+m+Nat.clog 2 n) + boxFactor n q

theorem fixedPrecision (hn : 2^32 ≤ N) (m n q : ℕ) :
    let L := fixedFactor m n q * precision N
    151*precision N ≤ L ∧ n ≤ L ∧ q ≤ L ∧ coeffBits N + 7 ≤ L ∧
    Catalogue.sampleWidth n N ≤ L ∧ Catalogue.rowWidth n N ≤ L ∧
    Catalogue.leafWidth m n N ≤ L ∧ Catalogue.width n q N ≤ L := by
  intro L
  have hp := precisionPos N
  have ht : fixedFactor m n q ≤ L := Nat.le_mul_of_pos_right _ hp
  have hu (k : ℕ) (hk : k ≤ fixedFactor m n q) : k*precision N ≤ L :=
    Nat.mul_le_mul_right _ hk
  have he := hu 151 (by unfold fixedFactor; omega)
  have hc := coeffLinear (show 2 ≤ N by omega)
  unfold fixedFactor at ht
  exact ⟨he,by omega,by omega,by omega,
    (samplePrecision n N).trans (hu _ (by unfold fixedFactor; omega)),
    (rowPrecision n N).trans (hu _ (by unfold fixedFactor; omega)),
    (leafPrecision (by omega : 2 ≤ N) m n).trans (hu _ (by unfold fixedFactor; omega)),
    (boxPrecision n q N).trans (hu _ (by unfold fixedFactor; omega))⟩

#print axioms fixedPrecision
end Rectangles.Analysis.Digits.Fast.RegularCount
