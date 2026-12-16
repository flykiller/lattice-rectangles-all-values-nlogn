import IntegerSeeds
noncomputable section
namespace Rectangles.Analysis.Line.ZTransform
open Fixed Safe Far Words
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {B d g R N M i : ℕ} {u : Inputs}

def treeFits (R B L : ℕ) (t x : Array VecZ) : ℕ → ℕ → ℕ → Prop
  | 0, a, _ => fits R (load x a)
  | j+1, a, s =>
    treeFits R B L t x j a (s*2) ∧ treeFits R B L t x j (a+s) (s*2) ∧
    ∀ k < 2^(j+1), fits R (load (build (2^B) L t x (j+1) a s).data k)

theorem signedCap {v : VecZ} {c : ℕ} (h : ‖unpack B v‖ ≤ 2^c) (hr : c+B+2 ≤ R) :
    fits R v := by
  have aux (a : ℤ) (ha : |(a:ℝ) / 2^B| ≤ ‖unpack B v‖) : |a| < (2:ℤ)^(R-1) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^B)] at ha
    have hu := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^B)).mp (ha.trans h)
    rw [← pow_add] at hu
    exact_mod_cast hu.trans_lt
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega : c+B < R-1))
  exact ⟨aux _ (Complex.abs_re_le_norm (unpack B v)),aux _ (Complex.abs_im_le_norm (unpack B v))⟩

theorem nodeCap (B g R L : ℕ) (t x : Array VecZ) (d a s : ℕ)
    (ht : ∀ i, ‖unpack B (phase L t i)‖ ≤ 2)
    (hx : ∀ i < 2^d, ‖unpack B (load x (a+s*i))‖ ≤ 2^g) (hr : g+2*d+B+2 ≤ R) :
    treeFits R B L t x d a s ∧
    ∀ k < 2^d, ‖unpack B (load (build (2^B) L t x d a s).data k)‖ ≤ 2^(g+2*d) := by
  induction d generalizing a s with
  | zero =>
    have h : ‖unpack B (load x a)‖ ≤ 2^g := by simpa using hx 0 (by simp)
    refine ⟨signedCap h (by omega),fun k hk => ?_⟩
    rw [show k = 0 by simpa using hk]
    simpa [build,load,Array.getD_eq_getD_getElem?] using h
  | succ d ih =>
    rw [pow_succ 2 d] at hx
    obtain ⟨l,u⟩ := ih a (s*2) (fun i hi => by rw [mul_assoc]; exact hx _ (by omega)) (by omega)
    obtain ⟨r,v⟩ := ih (a+s) (s*2) (fun i hi => by
      rw [show a+s+s*2*i=a+s*(2*i+1) by ring]; exact hx _ (by omega)) (by omega)
    suffices h : ∀ k < 2^(d+1), ‖unpack B (load (build (2^B) L t x (d+1) a s).data k)‖ ≤
        2^(g+2*(d+1)) from ⟨⟨l,r,fun k hk => signedCap (h k hk) hr⟩,h⟩
    intro k hk
    have hi := Nat.mod_lt k (by positivity : 0 < 2^d)
    have hb : k < (build (2^B) L t x d a (s*2)).data.size*2 := by
      rw [(charges _ _ _ _ _ _ _).1,← pow_succ]; exact hk
    rw [build]
    dsimp only
    rw [loadFn _ hb]
    simp only [(charges _ _ _ _ d a (s*2)).1]
    rw [butterflyEq]
    have q (z : ℂ) : ‖quant B z‖ ≤ 1 + ‖z‖ := by
      have h := norm_add_le (quant B z-z) z
      rw [sub_add_cancel] at h
      exact h.trans (add_le_add ((quantBound B z).trans (stepSmall B)) le_rfl)
    refine (q _).trans (le_trans (add_le_add (le_refl 1) (norm_add_le _ _)) ?_)
    rw [norm_mul,show g+2*(d+1) = g+2*d+2 by omega,pow_add]
    have h := mul_le_mul (ht (s*k)) (v _ hi) (norm_nonneg _) (by norm_num)
    exact (add_le_add (one_le_pow₀ (n:=g+2*d) (by norm_num : (1:ℝ) ≤ 2))
      (add_le_add (u _ hi) h)).trans_eq (by ring)

def width (M : ℕ) := 3*high M+6

theorem treeSafe (hM : 2 ≤ M) (h : admissible N M u) :
    treeFits (width M) (workBits M) (grid M) u.twiddle u.samples (Safe.levels M) 0 1 ∧
    (∀ i < grid M, fits (width M) (load u.twiddle i)) ∧
    (∀ i < grid M, fits (width M) (load u.samples i)) := by
  have hm : 0 < grid M := by have := gridBounds M hM; omega
  have hz : ‖(root (grid M))⁻¹‖ = 1 := by
    rw [norm_inv,(Poles.primitiveRoot hm).norm'_eq_one hm.ne',inv_one]
  have ht (i : ℕ) (hi : i < grid M) : ‖unpack (workBits M) (load u.twiddle i)‖ ≤ 2 := by
    have e := (norm_sub_le_norm_sub_add_norm_sub _ ((root (grid M))⁻¹ ^ i) (0:ℂ)).trans
      (add_le_add (h.1 i hi) le_rfl)
    rw [sub_zero,sub_zero,norm_pow,hz,one_pow] at e
    linarith only [e,stepSmall (workBits M)]
  have hx (i : ℕ) (hi : i < grid M) : ‖unpack (workBits M) (load u.samples i)‖ ≤
      2^(Safe.guardBits M+1) := by
    have e := norm_sub_le_norm_sub_add_norm_sub (unpack (workBits M) (load u.samples i)) (prunedData M i) 0
    rw [sub_zero,sub_zero] at e
    rw [pow_succ]
    exact e.trans ((add_le_add (h.2.1 i hi) (pointBound hM i)).trans
      (by have z := ampGuard M; have w := ampOne hM; unfold amplitude at z w; linarith only [z,w,stepSmall (workBits M)]))
  refine ⟨(nodeCap _ (Safe.guardBits M+1) _ _ _ _ _ _ _
    (fun i => ht _ (Nat.mod_lt i hm)) (fun i hi => by rw [one_mul,zero_add]; exact hx i hi)
    (by unfold width high workBits; omega)).1,fun i hi => ?_,fun i hi => ?_⟩
  · exact signedCap (c:=1) (by simpa using ht i hi) (by unfold width high; omega)
  · exact signedCap (hx i hi) (by unfold width high workBits; omega)


theorem scaleCap (hM : 2 ≤ M) (h : admissible N M u) (hm : N ≤ M)
    (hi : 0 < i) (hu : i ≤ N) :
    ‖unpack (workBits M) (load u.scale i)‖ ≤ 2^(workBits M+1) := by
  have h0 : 0 < grid M := by have := gridBounds M hM; omega
  have hs : ‖scaleOut M i‖ ≤ 2^workBits M := by
    have hg := (growthCap hM (hu.trans hm)).2
    rw [scaleOut,mul_inv,← inv_pow,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
    refine le_trans (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast h0 : (1:ℝ) ≤ grid M))) ?_
    exact hg.trans (Words.grow (by unfold workBits; omega))
  have e := norm_sub_le_norm_sub_add_norm_sub (unpack (workBits M) (load u.scale i)) (scaleOut M i) 0
  rw [sub_zero,sub_zero] at e
  rw [pow_succ]
  linarith only [e,h.2.2.2 i hi hu,hs,stepSmall (workBits M),
    one_le_pow₀ (n:=workBits M) (by norm_num : (1:ℝ) ≤ 2)]

theorem targetCap (hM : 2 ≤ M) (hi : 0 < i) (hu : i ≤ M) : ‖target i‖ ≤ 2^(workBits M+1) := by
  have hk : (M:ℝ)^4 ≤ 2^workBits M := by
    have he : (M:ℝ) ≤ 2^Safe.levels M := by
      have := (gridBounds M hM).1
      exact_mod_cast this.le
    refine le_trans (pow_le_pow_left₀ (by positivity) he 4) ?_
    rw [← pow_mul]
    exact Words.grow (by unfold workBits Safe.guardBits; omega)
  have hc (w : Bool) : ‖(raw w i : ℂ)‖ ≤ 2^workBits M := by
    have hp := (FastSieve.stageBound (f:=raw) (fun _ _ _ _ => rfl) w
      (ps:=[]) (by simp [FastSieve.valid]) hi hu).1
    change 0 ≤ raw w i at hp
    rw [Complex.norm_intCast,abs_of_nonneg (by exact_mod_cast hp : (0:ℝ) ≤ raw w i)]
    exact le_trans (by exact_mod_cast FastSieve.rawCap hi hu w) hk
  unfold target pack
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,pow_succ,mul_two]
  exact add_le_add (hc _) (hc _)

theorem readoutSafe (hM : 2 ≤ M) (h : admissible N M u) (hm : N ≤ M)
    (hi : 0 < i) (hu : i ≤ N) :
    fits (width M) (load u.scale i) ∧ fits (width M) (load u.main i) ∧
    fits (2*width M+4) (combine (2^workBits M) u (transform (2^workBits M) (Safe.levels M) u) i) := by
  have s := scaleCap hM h hm hi hu
  have y := transformCap hM h (hu.trans hm)
  have b := y.trans (Words.grow (show Safe.levels M + Safe.guardBits M ≤ workBits M by unfold workBits; omega))
  have hout : ‖combinedValue M u i‖ ≤ 2^(workBits M+2) := by
    have e := norm_sub_le_norm_sub_add_norm_sub (combinedValue M u i) (target i) 0
    rw [sub_zero,sub_zero] at e
    rw [show workBits M+2=workBits M+1+1 by omega,pow_succ]
    linarith only [e,finalError hM h hi hu hm,targetCap hM hi (hu.trans hm),
      one_le_pow₀ (n:=workBits M+1) (by norm_num : (1:ℝ) ≤ 2)]
  have ha : ‖unpack (workBits M) (load u.main i)‖ ≤ 2^(2*workBits M+3) := by
    let x := unpack (workBits M) (load u.main i)
    let z := unpack (workBits M) (load u.scale i) * outValue M u i
    have hv : ‖x+z‖ ≤ 2^(workBits M+2) := by
      rw [combinedValue,combine,macEq] at hout
      exact hout
    have hz : ‖z‖ ≤ 2^(2*workBits M+1) := by
      unfold z; rw [norm_mul]
      exact (mul_le_mul s b (norm_nonneg _) (by positivity)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    have e := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at e
    rw [show 2*workBits M+3=2*workBits M+2+1 by omega,pow_succ,mul_two]
    exact e.trans (add_le_add (hv.trans (Words.grow (by omega))) (hz.trans (Words.grow (by omega))))
  exact ⟨signedCap s (by unfold width high; omega),signedCap ha (by unfold width high; omega),
    signedCap hout (by unfold width high; omega)⟩

end Rectangles.Analysis.Line.ZTransform
