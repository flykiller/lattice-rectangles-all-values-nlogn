import SharedRange
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N s m l r : ℕ}

def addressZ (C : ChartZ) := (Nat.clog 2 C.s.A, Nat.clog 2 C.s.B)
def digitsZ (N s : ℕ) (C : ChartZ) := (digitZ N (offZ N s C),digitZ N (slZ N s C))

def frameAt (N : ℕ) (z : ℕ × ℕ) (k : VecZ × VecZ) : Option FrameZ :=
  if z ∈ shapeCodes N ∧ k ∈ keysZ N globalCap then
    some (makeFrame N oneZ (secondZ (2^z.2)) (firstZ (2^z.1)) k)
  else none

theorem fetchExact (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := orientZ N s (tileChart N s m l r)
    frameAt N (addressZ C) (digitsZ N s C) = some (frameChart N s C) := by
  intro C
  obtain ⟨z,hz,_,_,h1,h2,_⟩ := allAddresses hN hm ht hl he
  have ha : addressZ C = z := by
    change C.s.A = _ at h1
    change C.s.B = _ at h2
    rw [addressZ,h1,h2,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)]
  obtain ⟨hu,hv⟩ := chartRange hN hm ht hl he
  have hk : digitsZ N s C ∈ keysZ N globalCap := mem_product.mpr ⟨digitMem hu,digitMem hv⟩
  rw [ha,frameAt,ite_eq_left ⟨hz,hk⟩,← h1,← h2]
  rfl

def catalogueRead (N s : ℕ) (C : ChartZ) (w p : Bool) : ℂ :=
  match frameAt N (addressZ C) (digitsZ N s C) with
  | none => 0
  | some F =>
    linearRead C.s F axesZ (weightZ N C p) w (growthR N)
      (diffZ N (offZ N s C)) (diffZ N (slZ N s C)) (scaleZ N s C) +
    stripValue N s w p ((skipped C.s F).image (idx C))

theorem catalogueBudget (hN : 2 ≤ N) (hm : 0 < m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ N.sqrt) (hr : r ≤ N.sqrt) (he : enabled N s m l r) (w p : Bool) :
    let C := tileChart N s m l r
    ‖catalogueRead N s (orientZ N s C) w p - ∑ i ∈ chartSet C, targetRow N s w p i‖ ≤
      (chartSet C).card * (tolerance N s / N.sqrt) := by
  intro C
  have hc := orientFits (tileFits hN hr hm (ht.trans (capBound N)) he)
  have hh := chartBudget hN hc w p
  rw [orientSet] at hh
  rw [catalogueRead,fetchExact hN hm ht hl he]
  exact hh

end Rectangles.Analysis.Line
