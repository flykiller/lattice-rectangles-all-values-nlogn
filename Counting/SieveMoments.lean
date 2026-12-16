import SieveWidths

namespace Rectangles.FastSieve
open Analysis
variable {N k n : ℕ} {x y : Sieve.Table}

def weightsOK (N : ℕ) (x y : Sieve.Table) :=
  ∀ i, 0 < i → i ≤ N → 0 ≤ x i ∧ x i ≤ 6*(N:ℤ)^5 ∧ 0 ≤ y i ∧ y i ≤ 4*(N:ℤ)^5

def xTable (N : ℕ) (f : Estimates) :=
  X (read (column N false (plan N N).rev (f false)))
def yTable (N : ℕ) (f : Estimates) :=
  Y (read (column N true (plan N N).rev (f true)))

theorem weightsBound {f : Estimates} (hf : exactInput N f) :
    weightsOK N (xTable N f) (yTable N f) := by
  intro i hi hu
  unfold xTable yTable X Y
  rw [(columnPrimitive hf false).2 i hi hu,(columnPrimitive hf true).2 i hi hu]
  obtain ⟨a,b⟩ := primitiveBound hi hu false
  obtain ⟨c,d⟩ := primitiveBound hi hu true
  have hn : (N:ℤ) ≤ (N:ℤ)^5 := by
    simpa using (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ N) (by decide : 1 ≤ 5))
  omega

def span (u v : ℤ) := 0 ≤ v ∧ v ≤ u

def smallState (N k : ℕ) (s : Moments) :=
  span (k*(6*(N:ℤ)^5)) s.x0 ∧ span (k*(6*(N:ℤ)^6)) s.x1 ∧
  span (k*(6*(N:ℤ)^7)) s.x2 ∧ span (k*(4*(N:ℤ)^5)) s.y0 ∧ span (k*(4*(N:ℤ)^6)) s.y1

theorem spanAdd {u v t : ℤ} (a : span (k*t) u) (b : span t v) :
    span ((k+1:ℕ)*t) (u+v) := by
  unfold span at *
  push_cast
  rw [add_mul,one_mul]
  omega

theorem spanMul {t u : ℤ} (h : span t u) (hn : n ≤ N) : span ((N:ℤ)*t) (n*u) :=
  ⟨mul_nonneg (by positivity) h.1,
    mul_le_mul (by exact_mod_cast hn) h.2 h.1 (by positivity)⟩

theorem momentBound (h : weightsOK N x y) (hk : k ≤ N) :
    smallState N k (stream N k x y).acc := by
  rw [(streamSpec N k x y).1]
  induction k with
  | zero => simp [smallState,scan,span]
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (by omega)
    obtain ⟨hx,hx',hy,hy'⟩ := h (k+1) (by omega) hk
    have hu := spanMul ⟨hx,hx'⟩ hk
    have hv := spanMul hu hk
    have hw := spanMul ⟨hy,hy'⟩ hk
    rw [show (N:ℤ)*(6*(N:ℤ)^5)=6*N^6 by ring] at hu
    rw [show (N:ℤ)*((N:ℤ)*(6*(N:ℤ)^5))=6*N^7 by ring,← mul_assoc] at hv
    rw [show (N:ℤ)*(4*(N:ℤ)^5)=4*N^6 by ring] at hw
    exact ⟨spanAdd a ⟨hx,hx'⟩,spanAdd b hu,spanAdd c hv,spanAdd d ⟨hy,hy'⟩,spanAdd e hw⟩

theorem spanExtend {t : ℤ} {s : ℤ} (h : span (k*t) s) (hk : k ≤ N) (ht : 0 ≤ t) :
    span ((N:ℤ)*t) s :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht)⟩

def smallOutput (N : ℕ) (s : Moments) (z : ℤ) :=
  let u := (N:ℤ)^8
  span (6*u) (z*z*s.x0) ∧ span (12*u) (2*z*s.x1) ∧ span (6*u) s.x2 ∧
  span (4*u) (z*s.y0) ∧ span (4*u) s.y1 ∧
  span (2*u) (z*(z-1)*(z-1)*(2*z-1)) ∧
  |value s z| ≤ 32*u ∧ |baseline z + value s z| < 2^(8*precision N+6)

set_option maxHeartbeats 600000 in
theorem outputBound {s : Moments} (hs : smallState N k s) (hk : k ≤ N)
    (hn : 0 < n) (hu : n ≤ N) : smallOutput N s n := by
  obtain ⟨a,b,c,d,e⟩ := hs
  have nn : (1:ℤ) ≤ N := by omega
  have A := spanMul (spanMul (spanExtend a hk (by positivity)) hu) hu
  have B := spanMul (spanExtend b hk (by positivity)) hu
  have C := spanExtend c hk (by positivity)
  have D := spanMul (spanExtend d hk (by positivity)) hu
  have E := spanExtend e hk (by positivity)
  rw [show (N:ℤ)*(N*(N*(6*(N:ℤ)^5))) = 6*N^8 by ring,← mul_assoc] at A
  rw [show (N:ℤ)*(N*(6*(N:ℤ)^6)) = 6*N^8 by ring] at B
  rw [show (N:ℤ)*(6*(N:ℤ)^7) = 6*N^8 by ring] at C
  rw [show (N:ℤ)*(N*(4*(N:ℤ)^5)) = 4*N^7 by ring] at D
  rw [show (N:ℤ)*(4*(N:ℤ)^6) = 4*N^7 by ring] at E
  have H := pow_le_pow_right₀ nn (by decide : 7 ≤ 8)
  have F : span (2*(N:ℤ)^8) ((n:ℤ)*(n-1)*(n-1)*(2*n-1)) := by
    have j : 0 ≤ (n:ℤ)-1 := by omega
    have g : 0 ≤ 2*(n:ℤ)-1 := by omega
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (N:ℤ)*N*N*(2*N) := by gcongr <;> omega
      _ = 2*(N:ℤ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nn (by decide)) (by decide)
  have hN : (N:ℤ) < 2^precision N := by
    have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    exact_mod_cast (show N < 2^precision N by omega)
  have hi := pow_lt_pow_left₀ hN (by positivity) (by decide : 8 ≠ 0)
  rw [← pow_mul, mul_comm (precision N) 8] at hi
  unfold span at A B C D E F
  unfold smallOutput
  dsimp only
  rw [mul_assoc (2:ℤ) (n:ℤ) s.x1,pow_add]
  refine ⟨A,⟨by omega,by omega⟩,C,⟨by omega,by omega⟩,⟨by omega,by omega⟩,F,?_⟩
  rw [value,baseline,mul_assoc (2:ℤ) (n:ℤ) s.x1,abs_le,abs_lt]
  norm_num
  omega

end Rectangles.FastSieve
