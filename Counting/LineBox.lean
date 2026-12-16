import LineTotal
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {W Y x y u v : ℤ}

def detZ (W Y x y : ℤ) := W*y - Y*x
def rowZ (W Y x y : ℤ) := detZ W Y x y / (W.gcd Y:ℤ)
def boxKey (W Y x y : ℤ) := (rowZ W Y x y, (W.gcd Y:ℤ)*x/W)

theorem restoreZ (W Y x y : ℤ) :
    rowZ W Y x y * (W.gcd Y:ℤ) = detZ W Y x y :=
  Int.ediv_mul_cancel (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left W Y) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right W Y) _))

theorem keyInj (hw : 0 < W) (hg : 0 < (W.gcd Y:ℤ))
    (h : boxKey W Y x y = boxKey W Y u v) : x = u := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have he := restoreZ W Y x y
  rw [h1,restoreZ] at he
  unfold detZ at he
  let k := W.gcdA Y*(x-u)+W.gcdB Y*(y-v)
  have hk : (W.gcd Y:ℤ)*x = (W.gcd Y:ℤ)*u + W*k := by
    rw [Int.gcd_eq_gcd_ab]
    unfold k
    linear_combination (W.gcdB Y)*he
  rw [hk,Int.add_mul_ediv_left _ _ hw.ne'] at h2
  have : k = 0 := by omega
  rw [this,mul_zero,add_zero] at hk
  exact mul_left_cancel₀ hg.ne' hk

theorem boxBound {S : Finset ℕ} (X Z : ℕ → ℤ) (hx : Set.InjOn X ↑S)
    (hw : 0 < W) (hb : ∀ i ∈ S, 0 ≤ X i ∧ X i ≤ W)
    {A : ℝ} (hd : ∀ i ∈ S, |(detZ W Y (X i) (Z i):ℝ)| ≤ A)
    (hn : ∃ i ∈ S, detZ W Y (X i) (Z i) ≠ 0) :
    ∃ B : Finset (ℤ × ℤ), Set.InjOn (fun i => boxKey W Y (X i) (Z i)) ↑S ∧
    (∀ i ∈ S, boxKey W Y (X i) (Z i) ∈ B) ∧ (B.card:ℝ) ≤ 6*A := by
  let g : ℤ := W.gcd Y
  have hg : 0 < g := by
    have hh : g ∣ W := Int.gcd_dvd_left W Y
    have : g ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hh; omega
    unfold g at *
    omega
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  let d := ⌊A/g⌋
  have hr (i : ℕ) (hi : i ∈ S) : |rowZ W Y (X i) (Z i)| ≤ d := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,← Int.cast_mul,restoreZ]
    exact hd i hi
  obtain ⟨j,hj,hne⟩ := hn
  have hh : rowZ W Y (X j) (Z j) ≠ 0 := by
    intro hz
    apply hne
    rw [← restoreZ,hz,zero_mul]
  have h1 : 1 ≤ d := by have := (abs_pos.mpr hh).trans_le (hr j hj); omega
  refine ⟨Icc (-d) d ×ˢ Icc 0 g, fun i hi k hk he => hx hi hk (keyInj hw hg he),?_,?_⟩
  · intro i hi
    obtain ⟨h0,hW⟩ := hb i hi
    refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (hr i hi)),mem_Icc.mpr ⟨?_,?_⟩⟩
    · exact Int.ediv_nonneg (mul_nonneg hg.le h0) hw.le
    · change g * X i / W ≤ g
      exact (Int.ediv_le_of_le_mul hw (mul_le_mul_of_nonneg_left hW hg.le))
  · rw [card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul]
    have hh : (↑((d+1 - -d).toNat):ℝ) * ↑((g+1-0).toNat) ≤ (3*(d:ℝ))*(2*g) := by
      exact_mod_cast (show (((d+1 - -d).toNat:ℤ)*((g+1-0).toNat:ℤ)) ≤ (3*d)*(2*g) by
        exact mul_le_mul (by omega) (by omega) (by omega) (by omega))
    exact hh.trans (by linarith only [(le_div_iff₀ hp).mp (show (d:ℝ) ≤ A/g from Int.floor_le _)])
end Rectangles.Analysis.Line
