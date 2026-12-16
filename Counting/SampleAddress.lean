import SampleRegion
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Real Finset
variable {N s m l r a : ℕ} {u : ℝ}
theorem cornerBounds (hcl : closeTo N s m u) (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let T := tileChart N s m l r
    let x := exponentZ N u T.o.1 T.o.2
    ‖x‖ ≤ (N.sqrt:ℝ)*depth N + (uniformPlan N m).H/2 + 3*‖scaleZ N u (orientZ N u T)‖ ∧
    |x.re| ≤ ((N.sqrt:ℝ)+12*windowZ N m)*depth N := by
  intro T x
  let t := middle N s m
  let H := (uniformPlan N m).H
  let K := (N.sqrt:ℝ)
  have hz : |angle N u - t| * K ≤ H/16 := by
    have hu := hcl _ (le_refl N.sqrt)
    rw [← middleEq,abs_sub_comm] at hu
    rw [← abs_of_nonneg (show 0 ≤ K by unfold K; positivity),← abs_mul,sub_mul]
    change |angle N u * N.sqrt - t*N.sqrt| ≤ H/16
    rw [show angle N u * N.sqrt = turns N u N.sqrt by rfl]
    exact hu
  have hu : ‖scaleZ N u T‖ ≤ ‖scaleZ N u (orientZ N u T)‖ := by
    unfold orientZ
    split
    · rename_i h; exact h.le
    · exact le_rfl
  have hv : ‖scaleZ N u (transposeZ T)‖ ≤ ‖scaleZ N u (orientZ N u T)‖ := by
    unfold orientZ
    split
    · exact le_rfl
    · rename_i h; exact not_lt.mp h
  exact cornerControl hm ht hl he hz hu hv

private theorem orientRatios (N : ℕ) (s : ℝ) (T : ChartZ) :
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

theorem chartRange (hcl : closeTo N s m u) (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N u (tileChart N s m l r)
    keyRange N globalCap (offZ N u C) ∧ keyRange N globalCap (slZ N u C) := by
  have hu := scaleFloor (u := u) hm (ht.trans (capBound N)) he
  have hx := cornerBounds hcl hN hm ht hl he
  have hv := dominant N u (tileChart N s m l r)
  exact orientRatios N u (tileChart N s m l r)
    (pairControl hN hm ht hu.1 hv hu.2.1 hu.2.2 hx)

theorem allAddresses (hcl : closeTo N s m u) (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N u (tileChart N s m l r)
    ∃ z ∈ shapeCodes N, ∃ k ∈ keysZ N globalCap,
      C.s.A = 2^z.1 ∧ C.s.B = 2^z.2 ∧
      orderCode C.s.A C.s.B C.s.a C.s.b ∈ orderCodes (2^z.1) (2^z.2) ∧
      frameChart N u C = makeFrame N oneZ (secondZ (2^z.2)) (firstZ (2^z.1)) k := by
  intro C
  obtain ⟨ha,hb⟩ := chartRange hcl hN hm ht hl he
  obtain ⟨z,hz,h1,h2⟩ := orientShape (u:=u) hm (ht.trans (capBound N)) he
  change C.s.A = _ at h1
  change C.s.B = _ at h2
  refine ⟨z,hz,(digitZ N (offZ N u C),digitZ N (slZ N u C)),mem_product.mpr ⟨digitMem ha,digitMem hb⟩,h1,h2,?_,?_⟩
  · rw [← h1,← h2]; exact codeMem _ _ _ _
  · rw [← h1,← h2]; rfl
def digitsZ (N : ℕ) (u : ℝ) (C : ChartZ) := (digitZ N (offZ N u C),digitZ N (slZ N u C))
theorem fetchExact (hcl : closeTo N s m u) (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N u (tileChart N s m l r)
    frameAt N (addressZ C) (digitsZ N u C) = some (frameChart N u C) := by
  intro C
  obtain ⟨z,hz,_,_,h1,h2,_⟩ := allAddresses hcl hN hm ht hl he
  have ha : addressZ C = z := by
    change C.s.A = _ at h1
    change C.s.B = _ at h2
    rw [addressZ,h1,h2,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)]
  obtain ⟨hu,hv⟩ := chartRange hcl hN hm ht hl he
  have hk : digitsZ N u C ∈ keysZ N globalCap := mem_product.mpr ⟨digitMem hu,digitMem hv⟩
  rw [ha,frameAt,ite_eq_left ⟨hz,hk⟩,← h1,← h2]
  rfl

def catalogueRead (N : ℕ) (u : ℝ) (C : ChartZ) (w p : Bool) : ℂ :=
  match frameAt N (addressZ C) (digitsZ N u C) with
  | none => 0
  | some F =>
    linearRead C.s F axesZ (weightZ N C p) w (growthR N)
      (diffZ N (offZ N u C)) (diffZ N (slZ N u C)) (scaleZ N u C) +
    stripValue N u w p ((skipped C.s F).image (idx C))

theorem catalogueBudget (hcl : closeTo N s m u) (hfast : 2^32 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (hr : r ≤ N.sqrt) (he : enabled N s m l r) (w p : Bool) :
    let C := tileChart N s m l r
    ‖catalogueRead N u (orientZ N u C) w p - ∑ i ∈ chartSet C, targetRow N u w p i‖ ≤
      (chartSet C).card * (tolerance N u / N.sqrt) := by
  have hN : 2 ≤ N := by omega
  intro C
  have hc := orientFits (tileFits hcl hN hr hm (ht.trans (capBound N)) he)
  have hh := chartBudget hfast hc w p
  rw [orientSet] at hh
  rw [catalogueRead,fetchExact hcl hN hm ht hl he]
  exact hh

end Rectangles.Analysis.Line.Nodal
