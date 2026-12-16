import LineWide
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r i : ℕ}

def middle (N s m : ℕ) :=
  angle N s - localX N s (uniformPlan N m).J / (2*(uniformPlan N m).J)

def rest (N s m l r : ℕ) := Ioc l r \ kept N s m (Ioc l r)

theorem middleEq (N s m i : ℕ) :
    middle N s m * i = centerB N s i (uniformPlan N m).J := by
  unfold middle angle centerB turns slopeB
  ring

theorem memRest : i ∈ rest N s m l r ↔
    i ∈ Ioc l r ∧ |middle N s m*i - tag (middle N s m) i| < (uniformPlan N m).H := by
  rw [rest,mem_sdiff,kept,farSet,middleEq,tag,middleEq]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi,lt_of_not_ge (fun ht => h (mem_filter.mpr ⟨hi,ht⟩))⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi,fun ht => (not_le_of_gt h) (mem_filter.mp ht).2⟩

theorem closedRest (hn : (rest N s m l r).Nonempty) :
    ∃ δ : ℝ, δ < (uniformPlan N m).H ∧
      rest N s m l r = strip (middle N s m) δ (l+1) r := by
  let f := fun i : ℕ => |middle N s m*i - tag (middle N s m) i|
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ f hn
  have hj' : f j < (uniformPlan N m).H := (memRest.mp hj).2
  refine ⟨f j,hj',?_⟩
  ext i
  constructor
  · intro hi
    have := mem_Ioc.mp (memRest.mp hi).1
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hmax i hi⟩
  · intro hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    exact memRest.mpr ⟨mem_Ioc.mpr (by omega),lt_of_le_of_lt (mem_filter.mp hi).2 hj'⟩

theorem contract (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m)
    {n : ℕ} (hmn : 2*m ≤ n) :
    rest N s m l r \ kept N s n (rest N s m l r) = rest N s n l r := by
  have hs := nested hN s hm hmn (Ioc l r) (fun _ h => (mem_Ioc.mp h).2.trans hr)
  ext i
  have ha : i ∈ kept N s m (Ioc l r) → i ∈ kept N s n (Ioc l r) := fun h => hs h
  rw [mem_sdiff,rest,rest,mem_sdiff,mem_sdiff]
  constructor
  · rintro ⟨⟨hi,hx⟩,hy⟩
    exact ⟨hi,fun ht => hy (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,(mem_filter.mp ht).2⟩)⟩
  · rintro ⟨hi,hy⟩
    exact ⟨⟨hi,fun hx => hy (ha hx)⟩,fun ht => hy (mem_filter.mpr ⟨hi,(mem_filter.mp ht).2⟩)⟩

theorem contractThree (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m)
    {n k : ℕ} (hmn : 2*m ≤ n) (hnk : 2*n ≤ k) (rows : Plan) (w p : Bool) :
    lineChain rows N s w p [m,n,k] (Ioc l r) =
    valuePart N s m w p (kept N s m (Ioc l r)) +
    (valuePart N s n w p (kept N s n (rest N s m l r)) +
    (valuePart N s k w p (kept N s k (rest N s n l r)) +
    evaluateRows N s w p (rows s (rest N s k l r)) (rest N s k l r))) := by
  have he := contract (s:=s) (l:=l) hN hr hm hmn
  unfold rest at he
  simp only [lineChain,rest,he]
  have hf := contract (s:=s) (l:=l) hN hr (by omega : 0 < n) hnk
  unfold rest at hf
  rw [hf]

theorem restSmallPhase (hN : 2 ≤ N) (hr : r ≤ N.sqrt) (hm : 0 < m)
    (hh : (uniformPlan N m).H ≤ 1/(512*growthR N)) (hi : i ∈ rest N s m l r) :
    tag (angle N s) i = tag (middle N s m) i ∧
    |turns N s i - tag (middle N s m) i| ≤ 1/(256*growthR N) := by
  have ht := (memRest.mp hi).2
  have hd := driftBound hN s ((mem_Ioc.mp (memRest.mp hi).1).2.trans hr) hm
  rw [← middleEq] at hd
  rw [abs_sub_comm] at hd
  have hp : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hg : 0 < growthR N := by linarith
  have hb : |turns N s i - tag (middle N s m) i| ≤ 1/(256*growthR N) := by
    have hx : 1/(256*growthR N) = 2*(1/(512*growthR N)) := by field_simp; ring
    exact (abs_sub_le _ (middle N s m*i) _).trans (by linarith [abs_nonneg (middle N s m*i - tag (middle N s m) i)])
  refine ⟨?_,hb⟩
  have ha : angle N s*i = turns N s i := by unfold angle turns; ring
  unfold tag at *
  rw [ha]
  have h1 := round_le (turns N s i) (round (middle N s m*i))
  have h2 : 1/(256*growthR N) ≤ 1/256 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 := abs_sub_le (round (turns N s i):ℝ) (turns N s i) (round (middle N s m*i):ℝ)
  rw [abs_sub_comm (round (turns N s i):ℝ) (turns N s i)] at h3
  have h4 : |(round (turns N s i) - round (middle N s m*i):ℤ)| < 1 := by
    exact_mod_cast (show |(round (turns N s i):ℝ) - round (middle N s m*i)| < 1 by linarith only [h1,h2,h3,hb])
  have := abs_lt.mp h4
  omega
end Rectangles.Analysis.Line
