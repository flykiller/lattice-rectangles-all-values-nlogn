import FastSeedBank
import FastRegQuery
import FastRegInt
namespace Rectangles.Analysis.Digits.Fast.Regular
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}


-- These are the already quantized samples in the definition of Nodal.regular.
-- The executable builder accepts their integer representations and the scale.
noncomputable def sampleBits (N : ℕ) := Nodal.needBits (growthR N) orders
noncomputable def samples (N : ℕ) (w : Bool) : Words.Vector :=
  fun i => encode (sampleBits N) (remPart w (Nodal.nodes 8 (growthR N) 0 i))

theorem samplesEq (N : ℕ) (w : Bool) :
    (fun i => unpack (sampleBits N) (samples N w i)) = Nodal.regularValues w (growthR N) := by
  rfl


theorem componentValid (a b : ℕ) (v : Words.Vector) (j : Fin orders) :
    Ball.Valid a (componentZ orders a b v (Interp.roots orders a) j)
      (Fixed.component (fun i => unpack b (v i)) j.val) := by
  constructor
  · exact componentBound (Interp.massBound v b) _
  · rw [componentZ,Transfer.ratioEq,Interp.dotEq a b]
    exact Interp.coeffError a b v j


theorem coefficientValid (N a : ℕ) (w : Bool) (j : Fin orders) :
    Ball.Valid a (coefficient orders N a (sampleBits N) (samples N w) (Interp.roots orders a) j)
      (coeff N w j.val) := by
  have h := (componentValid a (sampleBits N) (samples N w) j).product
    (natValid a ((16*Short.radius N)^j.val))
  rw [samplesEq,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h


theorem commonGood (N : ℕ) :
    Good (common N) (Series.factor N (denominator N):ℂ) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have h := ((goodNum 2).product Series.piGood).divideNat
    (show 0 < 9*denominator N*denominator N by positivity)
  have he : denominator N = grid N := rfl
  simpa [common,Series.factor,he] using h



noncomputable def model (N a : ℕ) (w : Bool) :=
  build orders N a (sampleBits N) (samples N w)

theorem readValid (N a : ℕ) (w : Bool) (hi : i < orders) :
    Ball.Valid a ((model N a w).data.getD i (natZ 0)) (coeff N w i) := by
  simp only [model,build,tabGet _ _ hi]
  exact coefficientValid N a w ⟨i,hi⟩

theorem scaleValid (N a : ℕ) (w : Bool) :
    Ball.Valid a ⟨(model N a w).scale,8⟩ (Series.factor N (denominator N):ℂ) := by
  constructor
  · exact (commonGood N).bounded
  · simp only [model,build,Transfer.ratioEq,Nat.cast_one,div_one]
    exact ((commonGood N).accurate a).trans (le_mul_of_one_le_left (small _) (by norm_num))

end Rectangles.Analysis.Digits.Fast.Regular
