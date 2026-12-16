import FastFarCore
import FastBoxError
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

abbrev NodesZ := I → VecZ
structure Weights where
  den : ℕ
  num : I → ℤ

noncomputable def points (i : I) := (Wide.numerator i:ℚ)/524288-1
noncomputable def entry (j : ℕ) (i : I) := (Lagrange.basis univ points i).coeff j

theorem pointsEq (i : I) : (points i:ℂ) = Wide.fixed i := by
  simp [points,Wide.fixed]

theorem entryEq (j : ℕ) (i : I) :
    (entry j i:ℂ) = (Lagrange.basis univ Wide.fixed i).coeff j := by
  change Rat.castHom ℂ ((Lagrange.basis univ points i).coeff j) = _
  rw [← Polynomial.coeff_map]
  simp [Lagrange.basis,Polynomial.map_prod,Lagrange.basisDivisor,pointsEq]

noncomputable def common (v : I → ℚ) := ∏ i : I, (v i).den

theorem shared (v : I → ℚ) : 0 < common v ∧ ∀ i, (v i).den ∣ common v := by
  unfold common
  exact ⟨prod_pos (fun i _ => (v i).den_pos),
    fun i => dvd_prod_of_mem (fun k => (v k).den) (mem_univ i)⟩

noncomputable def line (j : ℕ) : Weights :=
  let D := common (entry j)
  ⟨D,fun i => (entry j i).num * (D/(entry j i).den:ℕ)⟩

theorem linePos (j : ℕ) : 0 < (line j).den :=
  (shared (entry j)).1

theorem scaleEq (q : ℚ) (D : ℕ) (hp : 0 < D) (hd : q.den ∣ D) :
    ((q.num*(D/q.den:ℕ):ℤ):ℂ)/D = (q:ℂ) := by
  have he : ((D/q.den:ℕ):ℂ) * q.den = D := by exact_mod_cast Nat.div_mul_cancel hd
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast hp.ne')
    (by exact_mod_cast q.den_pos.ne'),Int.cast_mul,Int.cast_natCast,mul_assoc,he]

theorem lineEq (j : ℕ) (i : I) :
    ((line j).num i:ℂ) / (line j).den = (Lagrange.basis univ Wide.fixed i).coeff j := by
  have hd : (entry j i).den ∣ (line j).den :=
    (shared (entry j)).2 i
  exact (scaleEq (entry j i) _ (linePos j) hd).trans (entryEq j i)

end Rectangles.Analysis.Digits.Fast.Transfer
