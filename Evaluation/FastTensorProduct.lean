import FastPassError
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {s : Shape} {A B E F H : ℕ} {f g : Ix s → VecZ} {x y : Ix s → ℂ}

def cross (H : ℕ) (u v : VecZ) := shrink (2^H) (times u v)

theorem crossError (H : ℕ) (u v : VecZ) :
    ‖unpack H (cross H u v) - unpack H u * unpack H v‖ ≤ stepSize H := by
  rw [cross,shrinkEq H H,timesEq]
  exact encodeBound _ _

def mixError (A B E F : ℕ) := 1 + A*F + E*(B+F)

theorem crossGood (hf : Within s H A E f x) (hg : Within s H B F g y) :
    Within s H (A*B+1) (mixError A B E F) (fun i => cross H (f i) (g i))
      (fun i => x i*y i) := by
  constructor
  · intro i
    have hu := norm_sub_le_norm_sub_add_norm_sub (unpack H (cross H (f i) (g i)))
      (unpack H (f i)*unpack H (g i)) 0
    rw [sub_zero,sub_zero,norm_mul] at hu
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm]
    exact hu.trans (add_le_add ((crossError H _ _).trans (stepSmall _))
      (mul_le_mul (hf.bound i) (hg.bound i) (norm_nonneg _) (by positivity)))
  · intro i
    have hy : ‖y i‖ ≤ (B:ℝ)+F := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (y i) (unpack H (g i)) 0
      rw [sub_zero,sub_zero,norm_sub_rev,add_comm] at hh
      exact hh.trans (add_le_add (hg.bound i)
        ((hg.error i).trans (mul_le_of_le_one_right (by positivity) (stepSmall _))))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (unpack H (f i)*unpack H (g i)) _).trans ?_
    have he : unpack H (f i)*unpack H (g i)-x i*y i =
        unpack H (f i)*(unpack H (g i)-y i)+(unpack H (f i)-x i)*y i := by ring
    rw [he]
    have h₁ := mul_le_mul (hf.bound i) (hg.error i) (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (hf.error i) hy (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (small H))
    rw [← norm_mul] at h₁ h₂
    refine (add_le_add (crossError H _ _) ((norm_add_le _ _).trans
      (add_le_add h₁ h₂))).trans_eq ?_
    simp only [mixError,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring

def initial (H : ℕ) (s : Shape) (a : Ix s → Code) := remember (fun i => (a i).eval H)

theorem initialGood (H : ℕ) {a : Ix s → Code} (h : ∀ i, Good (a i) (x i))
    (ha : ∀ i, (a i).bound ≤ A) : Within s H (A+1) 1 (initial H s a) x := by
  rw [initial,rememberEq]
  constructor
  · intro i
    rw [Nat.cast_add,Nat.cast_one]
    exact (h i).approxNorm H |>.trans (add_le_add_left (Nat.cast_le.mpr (ha i)) _)
  · intro i
    simpa only [Nat.cast_one,one_mul] using (h i).accurate H

def guard (s : Shape) (A B : ℕ) :=
  grow s (mixError (grow s (A+1)) (grow s (B+1)) (grow s 1) (grow s 1)) + 1

def finish (n H M g : ℕ) (v : VecZ) :=
  shrink (2^g) ((divide (liftZ H M v) n).eval H)

theorem finishGood {z : ℂ} {n b : ℕ} {v : VecZ} (hn : 0 < n)
    (hu : ‖unpack H v‖ ≤ (A:ℝ)) (he : ‖unpack H v-z‖ ≤ (E:ℝ)*stepSize H)
    (hH : H = b+extra (E+1)) :
    ‖unpack b (finish n H A (extra (E+1)) v) - z/(n:ℂ)‖ ≤ stepSize b := by
  rw [finish,shrinkEq b,← hH]
  apply rounded
  have hd := ((liftGood hu).divideNat hn).accurate H
  have hh : ‖unpack H v/(n:ℂ)-z/(n:ℂ)‖ ≤ (E:ℝ)*stepSize H := by
    rw [← sub_div,norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unpack H v/(n:ℂ)) _).trans
    ((add_le_add hd hh).trans ?_)
  have hx := extraStep b (E+1)
  rw [← hH,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] at hx
  exact hx

-- Two forward passes, one pointwise product, one inverse pass, then one
-- division by the total number of entries. No re-evaluation between axes.
def executeAll (s : Shape) (A B b : ℕ) (a c : Ix s → Code) : Ix s → VecZ :=
  let g := extra (guard s A B)
  let H := b+g
  let v := pass false H s (A+1) (initial H s a)
  let w := pass false H s (B+1) (initial H s c)
  let L := grow s (A+1)*grow s (B+1)+1
  let z := pass true H s L (remember fun i => cross H (v i) (w i))
  remember fun i => finish s.size H (grow s L) g (z i)

theorem executeAllGood (b : ℕ) {a c : Ix s → Code}
    (hx : ∀ i, Good (a i) (x i)) (hy : ∀ i, Good (c i) (y i))
    (ha : ∀ i, (a i).bound ≤ A) (hc : ∀ i, (c i).bound ≤ B) (k : Ix s) :
    ‖unpack b (executeAll s A B b a c k) -
      transformAll s true (fun i => transformAll s false x i * transformAll s false y i) k /
        s.size‖ ≤ stepSize b := by
  let H := b+extra (guard s A B)
  have hv := passGood false (initialGood H hx ha)
  have hw := passGood false (initialGood H hy hc)
  have hz := passGood true (crossGood hv hw)
  simp only [executeAll,rememberEq]
  exact finishGood (Nat.zero_lt_of_lt k.isLt) (hz.bound k) (hz.error k) rfl

end Rectangles.Analysis.Digits.Fast.Tensor
