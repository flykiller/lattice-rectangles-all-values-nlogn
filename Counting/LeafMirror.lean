import LeafBand
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
theorem leafLength (N : ℕ) : (leafM N:ℝ) ≤ 2*growthR N^2 := by
  rw [← radEq]; exact_mod_cast (levels N).2.2.2

set_option maxHeartbeats 800000 in
theorem leafMirrors (hn : n ≤ leafM N) (s l : ℕ) :
    mirrors (selected N s l n) (angle N s) := by
  intro x hx y hy z hz hxy hyz
  let t := angle N s
  have hh (i : ℕ) (hi : i ∈ selected N s l n) :
      l < i ∧ i ≤ l+n ∧ |nearby N s l i-tag t i| ≤ leafH N := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    refine ⟨hl,hu,?_⟩
    rw [(nearTag hn hi).2]
    exact (mem_filter.mp hi).2
  obtain ⟨hx',_,hx''⟩ := hh x hx
  obtain ⟨hz',hu,hz''⟩ := hh z hz
  have hw : 4*((z:ℝ)-x)*width N < 1 := by
    have hc : (z:ℝ) ≤ x+leafM N := by exact_mod_cast (show z ≤ x+leafM N by omega)
    have hr : 0 < growthR N := by unfold growthR; positivity
    rw [width,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [leafLength N,sq_pos_of_pos hr]
  have hd := determinant hxy hyz (nearTag hn hx).1 (nearTag hn hy).1 (nearTag hn hz).1 hw
  have hd' : ((y:ℝ)-x)*((tag t z:ℝ)-tag t x) = ((z:ℝ)-x)*((tag t y:ℝ)-tag t x) := by
    exact_mod_cast hd
  let f := fun i => nearby N s l i-tag t i
  have hc : (((z:ℤ)-x:ℤ):ℝ)*(f y-f x) = (((y:ℤ)-x:ℤ):ℝ)*(f z-f x) := by
    unfold f
    rw [nearAffine N s hx'.le,nearAffine N s hz'.le,nearAffine N s (by omega : l ≤ y)]
    push_cast
    linear_combination hd'
  have hb := convexChord (abs_le.mp hx'') (abs_le.mp hz'') (by omega) (by omega) (by omega) hc
  apply nearBack hn (mem_Ioc.mpr (by omega))
  have he : nearby N s l (x+z-y) - ((tag t x+tag t z-tag t y:ℤ):ℝ) = f x+f z-f y := by
    unfold f
    rw [nearAffine N s (by omega : l ≤ x+z-y),nearAffine N s hx'.le,nearAffine N s hz'.le,
      nearAffine N s (by omega : l ≤ y),Nat.cast_sub (by omega : y ≤ x+z)]
    push_cast
    ring
  rw [he]
  exact abs_le.mpr hb

theorem leafNearError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℕ) (w p : Bool) :
    let S := selected N s l n
    ‖stripValue N s w p S - ∑ i ∈ S, targetRow N s w p i‖ ≤ S.card*(tolerance N s/N.sqrt) := by
  apply mirrorsError (by omega) (leafMirrors hn s l)
  intro i hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  have hg : 0 < growthR N := by unfold growthR; positivity
  have hu : (N.sqrt:ℝ)*depth N ≤ 1/(32*growthR N) :=
    (lowDepth hN).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact ⟨by omega,by omega,short N s hu (l := 0)
    (mem_filter.mpr ⟨mem_Icc.mpr (by omega),(nearTag hn hi).1⟩)⟩

end Rectangles.Analysis.Line
