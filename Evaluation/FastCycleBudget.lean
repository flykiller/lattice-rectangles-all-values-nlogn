import FastHybrid
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- Tracks transform loads, butterfly outputs and the buffer capacities in
-- cyclic. The work of phase generation and fixed-point products is separate.
theorem cyclicCounts (n A B b : ℕ) (f g : ℕ → Code) (hn : 0 < n) :
    let v := cyclic n A B b f g
    v.data.size = n ∧ v.loads = 3*2^level n ∧
    v.outputs = 3*level n*2^level n ∧ v.peak ≤ 16*n := by
  let m := level n
  let H := postBits m A B b
  let G := firstBits m A B H
  let x := stage m 1 A (padCode n f) G
  let y := stage m 1 B (repeatCode n g) G
  let v := inverseStage m A B H x y
  obtain ⟨sx,lx,ox,px⟩ := stageCounts m 1 A (padCode n f) G
  obtain ⟨sy,ly,oy,py⟩ := stageCounts m 1 B (repeatCode n g) G
  obtain ⟨sv,lv,ov,pv⟩ := inverseCounts m A B H x y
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

theorem cyclicBound (n A B b : ℕ) (f g : ℕ → Code) (hn : 0 < n) :
    let v := cyclic n A B b f g
    v.loads ≤ 12*n ∧ v.outputs ≤ 12*n*(Nat.clog 2 n+1) ∧ v.peak ≤ 16*n := by
  obtain ⟨_,hl,ho,hp⟩ := cyclicCounts n A B b f g hn
  have h := (lengthBound hn).2
  refine ⟨hl.le.trans (by omega),ho.le.trans ?_,hp⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (levelBound n)) h).trans_eq (by ring)

end Rectangles.Analysis.Digits.Fast.Blue
