import FastBlueTransform
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem inverseCounts (m A B H : ℕ) (a b : Buffer) :
    let v := inverseStage m A B H a b
    v.data.size = 2^m ∧ v.loads = 2^m ∧ v.outputs = m*2^m ∧ v.peak ≤ 2*2^m :=
  stageCounts _ _ _ _ _

-- Tracks transform loads, butterfly outputs and the buffer capacities in
-- execute. The work of phase generation and fixed-point products is separate.
theorem executeCounts (n A b : ℕ) (f : ℕ → Code) (hn : 0 < n) :
    let v := execute n A b f
    v.data.size = n ∧ v.loads = 3*2^level n ∧
    v.outputs = 3*level n*2^level n ∧ v.peak ≤ 16*n := by
  let m := level n
  let H := finalBits m A b
  let G := firstBits m A 0 H
  let x := stage m 1 A (inputCode n f) G
  let y := stage m 1 0 (chirpCode n) G
  let v := inverseStage m A 0 H x y
  obtain ⟨sx,lx,ox,px⟩ := stageCounts m 1 A (inputCode n f) G
  obtain ⟨sy,ly,oy,py⟩ := stageCounts m 1 0 (chirpCode n) G
  obtain ⟨sv,lv,ov,pv⟩ := inverseCounts m A 0 H x y
  have h : 2^m ≤ 4*n := (lengthBound hn).2
  refine ⟨Array.size_ofFn,?_,?_,?_⟩
  · change x.loads + y.loads + v.loads = 3*2^m
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) lx ly) lv).trans (by ring)
  · change x.outputs + y.outputs + v.outputs = 3*m*2^m
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) ox oy) ov).trans (by ring)
  · change max x.peak (max (x.data.size+y.peak)
      (max (x.data.size+y.data.size+v.peak) (v.data.size+n))) ≤ 16*n
    change x.peak ≤ _ at px
    change y.peak ≤ _ at py
    change v.peak ≤ _ at pv
    change x.data.size = _ at sx
    change y.data.size = _ at sy
    change v.data.size = _ at sv
    omega

theorem levelBound (n : ℕ) : level n ≤ Nat.clog 2 n + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ,mul_comm 2 n]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem executeBound (n A b : ℕ) (f : ℕ → Code) (hn : 0 < n) :
    let v := execute n A b f
    v.loads ≤ 12*n ∧ v.outputs ≤ 12*n*(Nat.clog 2 n+1) ∧ v.peak ≤ 16*n := by
  obtain ⟨_,hl,ho,hp⟩ := executeCounts n A b f hn
  have h := (lengthBound hn).2
  refine ⟨hl.le.trans (by omega),ho.le.trans ?_,hp⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (levelBound n)) h).trans_eq (by ring)

end Rectangles.Analysis.Digits.Fast.Blue
