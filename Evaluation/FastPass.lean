import FastSpectrum
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- All stored axes have the same fixed-point scale. Rescaling reads two
-- integers and never evaluates a preceding transform again.
def liftZ (H A : ℕ) (v : VecZ) : Code :=
  ⟨A,fun b => shrink (2^H) (times (2^b,0) v)⟩

theorem liftGood {v : VecZ} {A H : ℕ} (h : ‖unpack H v‖ ≤ (A:ℝ)) :
    Good (liftZ H A v) (unpack H v) := by
  refine ⟨h,fun b => ?_⟩
  have one : unpack b (2^b,0) = 1 := by
    apply Complex.ext <;> simp [unpack]
  simp only [liftZ,shrinkEq b H,timesEq,one,one_mul]
  exact encodeBound _ _

def remember {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

theorem rememberEq {n : ℕ} {α : Type} (f : Fin n → α) : remember f = f := by
  funext i
  simp [remember]

def delta : Shape → ℕ
  | .one => 0
  | .axis n => if n = 1 then 0 else 1
  | .both a b => a.size * delta b + delta a

def grow (s : Shape) (A : ℕ) := s.size*A + delta s

def frequency {n : ℕ} (back : Bool) (k : Fin n) :=
  if back then (n-k.val)%n else k.val

def extend {n : ℕ} (f : Fin n → VecZ) (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 0

def binaryStep {n : ℕ} (f : Fin n → VecZ) (k : Fin n) : VecZ :=
  if k.val = 0 then extend f 0 + extend f 1 else extend f 0 - extend f 1

theorem transformAxis (n : ℕ) (back : Bool) (x : Fin n → ℂ) (k : Fin n) :
    transformAll (.axis n) back x k =
      ∑ i : Fin n, x i * kernel (.axis n) back i k := rfl

theorem binaryExact (back : Bool) (H : ℕ) (f : Fin 2 → VecZ) (k : Fin 2) :
    unpack H (binaryStep f k) =
      transformAll (.axis 2) back (fun i => unpack H (f i)) k := by
  have addZ (p q : VecZ) : unpack H (p+q) = unpack H p + unpack H q := by
    apply Complex.ext <;> simp [unpack,add_div]
  have negZ (p : VecZ) : unpack H (-p) = -unpack H p := by
    apply Complex.ext <;> simp [unpack,neg_div]
  have hw : wave 2 = -1 := (primitive (n:=2) (by decide)).eq_neg_one_of_two_right
  erw [transformAxis,Fin.sum_univ_two]
  fin_cases k <;> cases back <;>
    simp [binaryStep,extend,kernel,chi,hw,addZ,negZ,sub_eq_add_neg]

def axisPass (n : ℕ) (back : Bool) (H A : ℕ) (f : Fin n → VecZ) : Fin n → VecZ :=
  if n = 1 then f else if n = 2 then binaryStep f else
    let x := execute n A H (fun i => liftZ H A (extend f i))
    fun k => load x.data (frequency back k)

def pass (back : Bool) (H : ℕ) : (s : Shape) → ℕ → (Ix s → VecZ) → Ix s → VecZ
  | .one,_,f => f
  | .axis n,A,f => axisPass n back H A f
  | .both a b,A,f =>
    let rows := remember (fun i : Ix a => pass back H b A (fun j => f (join (i,j))))
    let cols := remember (fun j : Ix b => pass back H a (grow b A) (fun i => rows i j))
    remember (fun k => let p := (join (a:=a) (b:=b)).symm k; cols p.2 p.1)

theorem splitPass (a b : Shape) (back : Bool) (H A : ℕ) (f : Ix (.both a b) → VecZ)
    (k : Ix a) (l : Ix b) :
    pass back H (.both a b) A f (join (k,l)) =
      pass back H a (grow b A) (fun i => pass back H b A (fun j => f (join (i,j))) l) k := by
  simp only [pass,rememberEq,Equiv.symm_apply_apply]

theorem boundDelta (s : Shape) (h : 0 < s.size) : delta s + s.size ≤ s.size^2 := by
  induction s with
  | one => decide
  | axis n =>
    change 0 < n at h
    simp only [delta,Shape.size]
    split
    · nlinarith
    · have h2 : 2 ≤ n := by omega
      nlinarith
  | both a b ha hb =>
    rw [Shape.size] at h
    have hu : 0 < a.size := Nat.pos_of_ne_zero (by intro h0; rw [h0,zero_mul] at h; omega)
    have hv : 0 < b.size := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
    have hh := Nat.mul_le_mul_left a.size (hb hv)
    have he : a.size * b.size^2 + (a.size^2-a.size) ≤ a.size^2*b.size^2 := by
      have hh' := Nat.le_mul_of_pos_right (a.size^2-a.size) (show 0 < b.size^2 by positivity)
      rw [Nat.sub_mul] at hh'
      have hl := Nat.mul_le_mul_right (b.size^2) (show a.size ≤ a.size^2 by nlinarith)
      omega
    rw [delta,Shape.size,mul_pow]
    nlinarith [ha hu]

theorem frequencySpec {n : ℕ} (back : Bool) (i k : Fin n) :
    ((wave n)^frequency back k)^i.val = kernel (.axis n) back i k := by
  have hn := Nat.zero_lt_of_lt k.isLt
  cases back
  · rfl
  · have hh : wave n ^ ((n-k.val)%n) = (wave n^k.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [show wave n ^ ((n-k.val)%n) = wave n ^ (n-k.val) by
        conv_lhs => arg 2; arg 2; rw [(primitive hn).eq_orderOf]
        rw [pow_mod_orderOf]]
      rw [← pow_add,Nat.sub_add_cancel k.isLt.le,(primitive hn).pow_eq_one]
    simp only [kernel,chi,frequency,ite_true,hh,inv_pow]

theorem axisExact {n A H : ℕ} (back : Bool) {f : Fin n → VecZ}
    (hf : ∀ i, ‖unpack H (f i)‖ ≤ (A:ℝ)) (k : Fin n) :
    ‖unpack H (axisPass n back H A f k) -
       transformAll (.axis n) back (fun i => unpack H (f i)) k‖ ≤
      (delta (.axis n):ℝ)*stepSize H := by
  by_cases hn : n = 1
  · subst n
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    erw [transformAxis,Fin.sum_univ_one]
    cases back <;> simp [axisPass,kernel,chi,delta]
  by_cases hn' : n = 2
  · subst n
    rw [axisPass,ite_eq_right hn,ite_eq_left rfl,binaryExact,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (le_of_lt (by unfold stepSize; positivity))
  have hs : Signal n A (fun i => liftZ H A (extend f i)) (fun i => unpack H (extend f i)) := by
    constructor
    · intro i hi
      apply liftGood
      simpa only [extend,dite_eq_left hi] using hf ⟨i,hi⟩
    · intro i hi
      simpa only [extend,dite_eq_left hi] using
        (hf ⟨i,hi⟩).trans (show (A:ℝ) ≤ A+1 by simp)
  have hk : frequency back k < n := by
    unfold frequency
    split
    · exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    · exact k.isLt
  have hh := executeGood H hs hk
  rw [← Fin.sum_univ_eq_sum_range] at hh
  have he : transformAll (.axis n) back (fun i => unpack H (f i)) k =
      ∑ i : Fin n, unpack H (extend f i.val) * ((wave n)^frequency back k)^i.val := by
    erw [transformAxis]
    apply sum_congr rfl
    intro i _
    rw [frequencySpec back i k]
    simp [extend]
  rw [he]
  simpa only [axisPass,ite_eq_right hn,ite_eq_right hn',delta,Nat.cast_one,one_mul,wave] using hh

end Rectangles.Analysis.Digits.Fast.Tensor
