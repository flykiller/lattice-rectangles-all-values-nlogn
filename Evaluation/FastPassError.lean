import FastPass
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {s : Shape} {A E H : ℕ} {f : Ix s → VecZ} {x : Ix s → ℂ}

structure Within (s : Shape) (H A E : ℕ) (f : Ix s → VecZ) (x : Ix s → ℂ) : Prop where
  bound : ∀ i, ‖unpack H (f i)‖ ≤ (A:ℝ)
  error : ∀ i, ‖unpack H (f i) - x i‖ ≤ (E:ℝ)*stepSize H

theorem normKernel (s : Shape) (back : Bool) (i k : Ix s) :
    ‖kernel s back i k‖ = 1 := by
  cases back <;> simp [kernel,chiNorm]

theorem mag {R : ℝ} (back : Bool) (k : Ix s) (h : ∀ i, ‖x i‖ ≤ R) :
    ‖transformAll s back x k‖ ≤ (s.size:ℝ)*R := by
  unfold transformAll
  refine (norm_sum_le _ _).trans ?_
  have hh : ∑ _ : Ix s, R = (s.size:ℝ)*R := by simp [Ix]
  refine le_trans ?_ hh.le
  apply sum_le_sum
  intro i _
  rw [norm_mul,normKernel,mul_one]
  exact h i

theorem oneStep (back : Bool) (h : Within s H A E f x)
    (ht : ∀ k, ‖unpack H (pass back H s A f k) -
      transformAll s back (fun i => unpack H (f i)) k‖ ≤ (delta s:ℝ)*stepSize H) :
    Within s H (grow s A) (grow s E) (pass back H s A f) (transformAll s back x) := by
  let y := fun i => unpack H (f i)
  constructor
  · intro k
    have hu := norm_sub_le_norm_sub_add_norm_sub (unpack H (pass back H s A f k))
      (transformAll s back y k) 0
    rw [sub_zero,sub_zero] at hu
    refine hu.trans ((add_le_add (ht k) (mag back k h.bound)).trans ?_)
    rw [grow,Nat.cast_add,Nat.cast_mul,add_comm]
    exact add_le_add (le_refl _) (mul_le_of_le_one_right (by positivity) (stepSmall _))
  · intro k
    have hh := mag (x:=fun i => y i - x i) back k h.error
    have he : transformAll s back (fun i => y i - x i) k =
        transformAll s back y k - transformAll s back x k := by
      simp only [transformAll,sub_mul,sum_sub_distrib]
    rw [he] at hh
    refine (norm_sub_le_norm_sub_add_norm_sub _ (transformAll s back y k) _).trans
      ((add_le_add (ht k) hh).trans_eq ?_)
    simp only [grow,Nat.cast_add,Nat.cast_mul]
    ring

theorem growBoth (a b : Shape) (A : ℕ) :
    grow (.both a b) A = grow a (grow b A) := by
  simp only [grow,delta,Shape.size]; ring

theorem passGood (back : Bool) (h : Within s H A E f x) :
    Within s H (grow s A) (grow s E) (pass back H s A f) (transformAll s back x) := by
  induction s generalizing A E with
  | one =>
    apply oneStep back h
    intro k
    have hk : k = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst k
    have ho (x : Ix .one → ℂ) : transformAll .one back x (0 : Fin 1) =
        ∑ i : Fin 1, x i * kernel .one back i (0 : Fin 1) := rfl
    erw [ho,Fin.sum_univ_one]
    cases back <;> simp [pass,kernel,chi,delta]
  | axis n => exact oneStep back h (axisExact back h.bound)
  | both a b ha hb =>
    let rows := fun i : Ix a => pass back H b A (fun j => f (join (i,j)))
    let rowX := fun i : Ix a => transformAll b back (fun j => x (join (i,j)))
    have hr (i : Ix a) : Within b H (grow b A) (grow b E) (rows i) (rowX i) :=
      hb ⟨fun j => h.bound (join (i,j)), fun j => h.error (join (i,j))⟩
    have hc (j : Ix b) : Within a H (grow b A) (grow b E) (fun i => rows i j)
        (fun i => rowX i j) :=
      ⟨fun i => (hr i).bound j, fun i => (hr i).error j⟩
    rw [growBoth,growBoth]
    constructor
    · intro k
      obtain ⟨⟨i,j⟩,rfl⟩ := (join (a:=a) (b:=b)).surjective k
      rw [splitPass]
      exact (ha (hc j)).bound i
    · intro k
      obtain ⟨⟨i,j⟩,rfl⟩ := (join (a:=a) (b:=b)).surjective k
      rw [splitPass,bothTransform]
      exact (ha (hc j)).error i

end Rectangles.Analysis.Digits.Fast.Tensor
