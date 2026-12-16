import LineBitParams
import FastFieldCore
import LocalBound
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i : ℕ}

def leafH (N : ℕ) := 1/(512*growthR N^2)
def leafG (N : ℕ) := leafH N/(16*growthR N)
def leafD (N : ℕ) := leafG N/2
def phaseRate (N s : ℕ) : ℂ := ⟨angle N s,depth N/(2*π)⟩
def leafA (N s l : ℕ) := phaseRate N s*l - tag (angle N s) l
def leafB (N s : ℕ) := (phaseRate N s - (round (angle N s):ℂ))*leafM N
def leafDigit (N : ℕ) (z : ℂ) : VecZ := (round (z.re/leafD N),round (z.im/leafD N))
def leafUnpack (N : ℕ) (k : VecZ) : ℂ := ⟨k.1*leafD N,k.2*leafD N⟩
def leafKey (N s l : ℕ) : LeafKey := (leafDigit N (leafA N s l),leafDigit N (leafB N s))
def rel (N i : ℕ) := (i:ℝ)/leafM N
def basePoint (N : ℕ) (k : LeafKey) (i : ℕ) :=
  leafUnpack N k.1 + leafUnpack N k.2 * (rel N i:ℂ)
def centerLift (N : ℕ) (k : LeafKey) (i : ℕ) := round (basePoint N k i).re
def residual (N : ℕ) (k : LeafKey) (i : ℕ) :=
  (basePoint N k i).re - centerLift N k i
def poleDigit (N : ℕ) (k : LeafKey) (i : ℕ) := |residual N k i| ≤ leafH N
def liftLeaf (N s l i : ℕ) : ℤ :=
  tag (angle N s) l + round (angle N s)*i + centerLift N (leafKey N s l) i
def displace (N : ℕ) (z : ℂ) := (z-leafUnpack N (leafDigit N z))/(leafG N:ℂ)
def queryZ (N s l i : ℕ) :=
  displace N (leafA N s l) + displace N (leafB N s) * (rel N i:ℂ)

theorem gPositive (N : ℕ) : 0 < leafG N := by unfold leafG leafH growthR; positivity
theorem hPositive (N : ℕ) : 0 < leafH N := by unfold leafH growthR; positivity
theorem relRange (hi : i ≤ leafM N) : 0 ≤ rel N i ∧ rel N i ≤ 1 := by
  have hm : 0 < leafM N := (balanced N).pos
  exact ⟨by unfold rel; positivity,(div_le_one (by positivity : 0 < (leafM N:ℝ))).mpr (by exact_mod_cast hi)⟩

theorem dispBound (N : ℕ) (z : ℂ) : ‖displace N z‖ ≤ 1/2 := by
  have hg := gPositive N
  have hd : 0 < leafD N := by unfold leafD; positivity
  rw [displace,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,div_le_iff₀ hg]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,leafUnpack,leafDigit]
  have hx := snapBound hd z.re
  have hy := snapBound hd z.im
  rw [abs_sub_comm] at hx hy
  unfold snap at hx hy
  linarith [show leafD N = leafG N/2 from rfl]

theorem queryInside (hi : i ≤ leafM N) (s l : ℕ) : ‖queryZ N s l i‖ ≤ 1 := by
  unfold queryZ
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (relRange hi).1]
  exact (add_le_add (dispBound _ _) (mul_le_of_le_one_right (norm_nonneg _) (relRange hi).2 |>.trans
    (dispBound _ _))).trans_eq (by norm_num)

theorem leafIdentity (N s l i : ℕ) :
    let k := leafKey N s l
    basePoint N k i + leafG N * queryZ N s l i - (centerLift N k i:ℂ) =
    phaseRate N s * ((l+i:ℕ):ℂ) - liftLeaf N s l i := by
  intro k
  have hg : (leafG N:ℂ) ≠ 0 := by exact_mod_cast (gPositive N).ne'
  have hm : (leafM N:ℂ) ≠ 0 := by exact_mod_cast (show leafM N ≠ 0 from (balanced N).pos.ne')
  simp only [basePoint,k,leafKey,queryZ,displace,rel,Complex.ofReal_div,Complex.ofReal_natCast,
    liftLeaf,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_add]
  rw [mul_add,mul_div_cancel₀ _ hg,← mul_assoc,mul_div_cancel₀ _ hg]
  unfold leafA leafB
  field_simp
  ring

theorem leafDrift (s l : ℕ) (hi : i ≤ leafM N) :
    |angle N s*((l+i:ℕ):ℝ)-liftLeaf N s l i - residual N (leafKey N s l) i| ≤ leafG N := by
  have hh := congrArg Complex.re (leafIdentity N s l i)
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.intCast_re,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero] at hh
  have ht := (Complex.abs_re_le_norm _).trans (queryInside hi s l)
  have he : angle N s*((l+i:ℕ):ℝ)-liftLeaf N s l i - residual N (leafKey N s l) i =
      leafG N * (queryZ N s l i).re := by
    unfold residual
    change _ = (phaseRate N s).re * _ - _ at hh
    change (phaseRate N s).re * _ - _ - _ = _
    linarith only [hh]
  rw [he,abs_mul,abs_of_pos (gPositive N)]
  exact mul_le_of_le_one_right (gPositive _).le ht
end Rectangles.Analysis.Line
