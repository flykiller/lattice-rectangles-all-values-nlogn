import LeafMirror
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
def leafCell (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) : ℂ :=
  if poleDigit N k i then 0 else
    (if p then (i:ℂ) else 1)*(leafPoly N k w i).coeff d*(rel N i:ℂ)^(d-j)
def leafColumn (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :=
  scan (0:ℂ) (fun i a => leafCell N k w p d j (i+1)+a) (leafM N)

theorem stepIoc (n : ℕ) : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
  ext i; simp only [mem_insert,mem_Ioc]; omega

theorem leafColumnEq (hn : n ≤ leafM N) (k : LeafKey) (w p : Bool) (d j : ℕ) :
    (leafColumn N k w p d j).getD n 0 = ∑ i ∈ Ioc 0 n, leafCell N k w p d j i := by
  refine scanEq _ _ (fun t => ∑ i ∈ Ioc 0 t, leafCell N k w p d j i) (by simp) ?_ hn
  intro t
  rw [stepIoc,sum_insert (by simp)]

def leafSum (N s l n : ℕ) (w p : Bool) :=
  let k := leafKey N s l
  let x := displace N (leafA N s l)
  let y := displace N (leafB N s)
  ∑ d ∈ range 94, ∑ j ∈ range (d+1), x^j*y^(d-j)*d.choose j *
    (wt N p l * (leafColumn N k w false d j).getD n 0 +
     (if p then 1/(N.sqrt:ℂ) else 0) * (leafColumn N k w true d j).getD n 0)

def leafApprox (N s l : ℕ) (w p : Bool) (i : ℕ) :=
  wt N p (l+i)*(leafPoly N (leafKey N s l) w i).eval (queryZ N s l i)

set_option maxHeartbeats 800000 in
theorem leafSumEq (hn : n ≤ leafM N) (s l : ℕ) (w p : Bool) :
    leafSum N s l n w p = ∑ i ∈ Ioc 0 n, if poleDigit N (leafKey N s l) i then 0
      else leafApprox N s l w p i := by
  simp only [leafSum,leafColumnEq hn,mul_sum,← sum_add_distrib]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : poleDigit N (leafKey N s l) i
  · simp [leafCell,h]
  rw [ite_eq_right h,leafApprox,Polynomial.eval_eq_sum_range' (leafDegree _ _ _ _),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [queryZ,add_pow,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  cases p <;> simp [wt,leafCell,h] <;> ring

def leafRest (N s l n : ℕ) := Ioc l (l+n) \ selected N s l n

theorem leafShift (hn : n ≤ leafM N) (s l : ℕ) (w p : Bool) :
    leafSum N s l n w p = ∑ b ∈ leafRest N s l n, leafApprox N s l w p (b-l) := by
  rw [leafSumEq hn]
  simp only [← ite_not (poleDigit _ _ _),← sum_filter]
  refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ ?_
  · simp only [leafRest,selected,mem_sdiff,mem_filter,mem_Ioc,Nat.add_sub_cancel_left]
    intros; exact ⟨by omega,by tauto⟩
  · intro a _ b _ he; exact Nat.add_left_cancel he
  · intro b hb
    simp only [leafRest,selected,mem_sdiff,mem_filter,mem_Ioc] at hb
    exact ⟨b-l,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),by tauto⟩,Nat.add_sub_of_le hb.1.1.le⟩
  · simp

end Rectangles.Analysis.Line
