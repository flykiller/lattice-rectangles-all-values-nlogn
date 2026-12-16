import FastCookSeeds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Line.ZTransform
namespace Phases

def digits (N : ℕ) := 54*precision N+606

structure Small (p : Spec) : Prop where
  count : ∀ N, 2^32 ≤ N → p.count N ≤ 8*N
  seed : ∀ N, 2^32 ≤ N → Bounded (digits N) (p.ratio N)
  state : ∀ N, 2^32 ≤ N → ∀ i ≤ p.count N, Bounded (digits N) (p.raw N i)

theorem inverseSmall : Small inverse := by
  constructor
  · intro N hn
    exact (gridBounds N (by omega)).2.1.trans (by omega)
  · intro N hn
    obtain ⟨hl,hu⟩ := Exact.inverseWidth hn
    exact Exact.fromFits hu.1.1 hl
  · intro N hn i hi
    obtain ⟨hl,hu⟩ := Exact.inverseWidth hn
    exact Exact.fromFits (hu.1.2.2.1 i hi) hl

theorem radiusSmall : Small radius := by
  constructor
  · intro N hn
    change N+1 ≤ _
    omega
  · intro N hn
    obtain ⟨hl,hu⟩ := Exact.inverseWidth hn
    exact Exact.fromFits hu.1.2.1 hl
  · intro N hn i hi
    obtain ⟨hl,hu⟩ := Exact.inverseWidth hn
    exact Exact.fromFits (hu.1.2.2.2 i hi) hl

theorem unitRoot (N : ℕ) : ‖(root (MainFFT.len N))⁻¹‖ = 1 := by
  have hl := MainFFT.lenPos N
  rw [norm_inv,(Poles.primitiveRoot hl).norm'_eq_one hl.ne',inv_one]

theorem rootError (N : ℕ) :
    ‖unpack (MainFFT.seedBits N) (fftSeed N)-(root (MainFFT.len N))⁻¹‖ ≤
      stepSize (MainFFT.seedBits N) := by
  rw [← Seeds.rotationEq]
  apply Seeds.seedCorrect
  · exact MainFFT.lenPos _
  · have := MainFFT.lenPos N
    norm_num;omega
  · exact le_rfl

theorem rootSteps (hi : i ≤ MainFFT.len N) :
    3*i*stepSize (MainFFT.seedBits N) ≤ 1 := by
  rw [stepSize,← div_eq_mul_inv,div_le_one (by positivity)]
  have he : (i:ℝ) ≤ 2^MainFFT.stages N := by exact_mod_cast hi
  refine le_trans (b:=(2:ℝ)^(MainFFT.stages N+2)) ?_
    (Words.grow (by unfold MainFFT.seedBits; omega))
  rw [pow_add]
  linarith [show (0:ℝ) ≤ i by positivity]

theorem vectorSize {v : VecZ} {z : ℂ} (ha : ‖z‖ ≤ 1)
    (hb : ‖unpack (MainFFT.seedBits N) v-z‖ ≤ 1) :
    Bounded (digits N) v := by
  have ht : ‖unpack (MainFFT.seedBits N) v‖ ≤ 2^1 :=
    (norm_le_norm_sub_add _ z).trans ((add_le_add hb ha).trans_eq (by norm_num))
  have hh := (MainFFT.widthBound N).2.2
  exact Exact.fromFits (signedCap ht (by unfold digits; omega : 1+MainFFT.seedBits N+2 ≤ digits N)) le_rfl

theorem forwardSmall : Small forward := by
  refine ⟨mainSize,fun N _ => vectorSize (unitRoot N).le ((rootError N).trans (Panel.unitStep _)),?_⟩
  intro N _ i hi
  have hv : unpack (MainFFT.seedBits N) (forward.init N) = 1 := by
    change unpack (MainFFT.seedBits N) (2^MainFFT.seedBits N,0) = 1
    apply Complex.ext <;> simp [unpack]
  have ht := drift hv (by simp) (unitRoot N).ge (rootError N) (rootSteps (N:=N) hi)
  rw [unitRoot, one_pow, mul_one] at ht
  exact vectorSize (by rw [one_mul,norm_pow,unitRoot,one_pow]) (ht.trans (rootSteps hi))

end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
