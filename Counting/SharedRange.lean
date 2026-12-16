import SharedCorner
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r : ℕ}

def globalCap : ℕ := 4096

theorem ratioInRange {z w : ℂ} (hw : 0 < ‖w‖)
    (hz : ‖z‖ ≤ 7/2*‖w‖) (hu : |z.re| ≤ 832*decayZ N*‖w‖)
    (hr : |w.re| ≤ 832*decayZ N*‖w‖) : keyRange N globalCap (z/w) := by
  have ht := (decaySmall N).1
  unfold keyRange globalCap
  constructor
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div,div_le_iff₀ hw]
    linarith
  · rw [Complex.div_im,← sub_div,Complex.normSq_eq_norm_sq,abs_div,abs_of_pos (by positivity : 0 < ‖w‖^2)]
    push_cast
    rw [mul_div_assoc,← decayZ,div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul ((Complex.abs_im_le_norm _).trans hz) hr (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hu (Complex.abs_im_le_norm w) (abs_nonneg _) (by positivity)
    linarith only [h1,h2,mul_nonneg ht.le (sq_nonneg ‖w‖)]

theorem pairControl {x v w : ℂ} (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hw : 3*(uniformPlan N m).H ≤ ‖w‖) (hv : ‖v‖ ≤ ‖w‖)
    (hu : |w.re| ≤ 24*windowZ N m*depth N) (hr : |v.re| ≤ 24*windowZ N m*depth N)
    (hx : ‖x‖ ≤ (N.sqrt:ℝ)*depth N + (uniformPlan N m).H/2 + 3*‖w‖ ∧
        |x.re| ≤ ((N.sqrt:ℝ)+12*windowZ N m)*depth N) :
    keyRange N globalCap (x/w) ∧ keyRange N globalCap (v/w) := by
  have hh : 0 < (uniformPlan N m).H := by unfold uniformPlan; dsimp; unfold growthR; positivity
  have hp : 0 < ‖w‖ := by linarith
  have hd : 0 ≤ depth N := by unfold depth; positivity
  by_cases hs : precision N ≤ 60
  · have hs' (z : ℂ) (hz : ‖z‖ ≤ 32*‖w‖) : keyRange N globalCap (z/w) := by
      have hb : ‖z/w‖ ≤ 32 := by rw [norm_div,div_le_iff₀ hp]; exact hz
      unfold keyRange globalCap
      push_cast
      constructor
      · exact (Complex.abs_re_le_norm _).trans hb
      · rw [mul_div_assoc,← decayZ]
        exact ((Complex.abs_im_le_norm _).trans hb).trans (by linarith [smallDecayFloor hs])
    exact ⟨hs' x (by linarith [hx.1,globalDepth hN hm ht]),hs' v (by linarith)⟩
  have hk := depthWindow (by omega : 60 < precision N) hm ht
  have hq := mul_le_mul_of_nonneg_right (shortWindow (by omega) ht) hd
  have ha := mul_le_mul_of_nonneg_left hw (decaySmall N).1.le
  have hg := mul_le_mul_of_nonneg_right (largeDecayCeil (by omega : 60 < precision N)) hh.le
  have hl : |w.re| ≤ 832*decayZ N*‖w‖ := by linarith only [hu,hq,hk,ha]
  refine ⟨ratioInRange hp (by linarith only [hx.1,hk,hg,hw,hh]) ?_ hl,
          ratioInRange hp (by linarith only [hv,hp]) (by linarith only [hr,hq,hk,ha]) hl⟩
  linarith only [hx.2,hq,hk,ha,mul_pos (decaySmall N).1 hh]

private theorem orientRatios (N s : ℕ) (T : ChartZ) :
    let C := orientZ N s T
    let x := exponentZ N s T.o.1 T.o.2
    let w := scaleZ N s C
    let v := scaleZ N s (transposeZ C)
    keyRange N globalCap (x/w) ∧ keyRange N globalCap (v/w) →
      keyRange N globalCap (offZ N s C) ∧ keyRange N globalCap (slZ N s C) := by
  intro C x w v h
  have ho : C.o = T.o := by unfold C orientZ; split <;> rfl
  rw [offZ,ho]
  exact h

theorem chartRange (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N s (tileChart N s m l r)
    keyRange N globalCap (offZ N s C) ∧ keyRange N globalCap (slZ N s C) := by
  have hu := scaleFloor hm (ht.trans (capBound N)) he
  have hx := cornerBounds hN hm ht hl he
  have hv := dominant N s (tileChart N s m l r)
  exact orientRatios N s (tileChart N s m l r)
    (pairControl hN hm ht hu.1 hv hu.2.1 hu.2.2 hx)

theorem allAddresses (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N s (tileChart N s m l r)
    ∃ z ∈ shapeCodes N, ∃ k ∈ keysZ N globalCap,
      C.s.A = 2^z.1 ∧ C.s.B = 2^z.2 ∧
      orderCode C.s.A C.s.B C.s.a C.s.b ∈ orderCodes (2^z.1) (2^z.2) ∧
      frameChart N s C = makeFrame N oneZ (secondZ (2^z.2)) (firstZ (2^z.1)) k := by
  intro C
  obtain ⟨ha,hb⟩ := chartRange hN hm ht hl he
  obtain ⟨z,hz,h1,h2⟩ := orientShape hm (ht.trans (capBound N)) he
  change C.s.A = _ at h1
  change C.s.B = _ at h2
  refine ⟨z,hz,(digitZ N (offZ N s C),digitZ N (slZ N s C)),mem_product.mpr ⟨digitMem ha,digitMem hb⟩,h1,h2,?_,?_⟩
  · rw [← h1,← h2]; exact codeMem _ _ _ _
  · rw [← h1,← h2]; rfl

end Rectangles.Analysis.Line
