import FastExactGroup

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 70000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

attribute [local irreducible] columns

def pole (N : ℕ) (w : Bool) :=
  if w then (columns N).poles.highOrder else (columns N).poles.low

theorem close (hn : 2^32 ≤ N) (w : Bool) : MainFFT.close N w (pole N w) := by
  have t := (valid hn).2.2.2.2.2
  cases w
  · exact t.1
  · exact t.2.1

theorem phaseNorm (N i : ℕ) :
    ‖unpack (MainFFT.bits N) (ZTransform.phase (MainFFT.len N) (MainFFT.makePhase N) i)‖ ≤ 2 := by
  have h := (MainFFT.getPhase N i).trans (stepSmall _)
  have he : ‖(root (MainFFT.len N))⁻¹ ^ i‖ = 1 := by
    rw [norm_pow,norm_inv,(Poles.primitiveRoot (MainFFT.lenPos N)).norm'_eq_one
      (MainFFT.lenPos N).ne',inv_one,one_pow]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h he.le).trans_eq (by norm_num))

theorem inputNorm (hn : 2^32 ≤ N) (w : Bool) (hi : i < MainFFT.len N) :
    ‖unpack (MainFFT.bits N) (load (pole N w) i)‖ ≤ 2^(MainFFT.magnitude N+1) := by
  have h := (close hn w i hi).trans (mul_le_of_le_one_right (by norm_num) (stepSmall _))
  have g : ‖wideUniformArray N w i‖ ≤ 2^MainFFT.magnitude N :=
    Spread.uniformCap (by omega) _ _
  rw [pow_succ,mul_two]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans
    ((pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold MainFFT.magnitude;omega)))) g)

def tableBits (N : ℕ) := 29*precision N+377
def outBits (N : ℕ) := MainFFT.magnitude N+1 + 2*MainFFT.stages N

def pass (N : ℕ) (w : Bool) :=
  MainFFT.pass N (MainFFT.makePhase N) (pole N w)

theorem fftWidth (hn : 2^32 ≤ N) (w : Bool) :
    treeFits (tableBits N) (MainFFT.bits N) (MainFFT.len N) (MainFFT.makePhase N) (pole N w) (MainFFT.stages N) 0 1 ∧
    ∀ k < MainFFT.len N, ‖unpack (MainFFT.bits N) (load (pass N w).data k)‖ ≤ 2^outBits N := by
  apply nodeCap (MainFFT.bits N) (MainFFT.magnitude N+1) _ _ _ _ _ 0 1 (phaseNorm N)
  · intro j hj
    rw [one_mul,zero_add]
    exact inputNorm hn w hj
  · obtain ⟨hl,hh,_⟩ := MainFFT.widthBound N
    unfold tableBits MainFFT.magnitude
    omega

end Rectangles.Analysis.Digits.Fast.Exact
