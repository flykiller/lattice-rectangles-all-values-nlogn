import FastBluestein

namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform Poles
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def margin (m A : ℕ) := extra (4^m*(A+2))

def stage (m p A : ℕ) (f : ℕ → Code) (B : ℕ) : Buffer :=
  let L := 2^m
  let H := B+margin m A
  let t := Array.ofFn fun i : Fin L => (Digits.phase L (p*i.val)).eval H
  let x := Array.ofFn fun i : Fin L => (f i.val).eval H
  ZTransform.build (2^H) L t x m 0 1

def digitAt (m A : ℕ) (v : Buffer) (k : ℕ) :=
  ZTransform.shrink (2^margin m A) (load v.data k)

def fftCode (m p A : ℕ) (f : ℕ → Code) (k : ℕ) : Code :=
  ⟨2^m*(A+1),fun B => digitAt m A (stage m p A f B) k⟩

def shared (m p A : ℕ) (f : ℕ → Code) (H : ℕ) : ℕ → Code :=
  let v := stage m p A f H
  fun k => Cached.stored (fftCode m p A f k) H (digitAt m A v k)

theorem stageCounts (m p A : ℕ) (f : ℕ → Code) (B : ℕ) :
    let b := stage m p A f B
    b.data.size = 2^m ∧ b.loads = 2^m ∧ b.outputs = m*2^m ∧ b.peak ≤ 2*2^m :=
  charges _ _ _ _ _ _ _

noncomputable section
variable {m A k : ℕ} {f : ℕ → Code} {x : ℕ → ℂ}

structure Signal (n A : ℕ) (f : ℕ → Code) (x : ℕ → ℂ) : Prop where
  good : ∀ i < n, Good (f i) (x i)
  cap : ∀ i < n, ‖x i‖ ≤ (A:ℝ)+1

theorem fftGood (p : ℕ) (h : Signal (2^m) A f x) (hk : k < 2^m) :
    Good (fftCode m p A f k) (Radix.dft m (root (2^m)^p) x k) := by
  let L := 2^m
  let z := root L ^ p
  have hp : 0 < L := by unfold L; positivity
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_pow,(primitiveRoot hp).norm'_eq_one hp.ne',one_pow]
  have hw : z^(2^m) = 1 := by
    unfold z
    rw [← pow_mul,mul_comm,pow_mul,(primitiveRoot hp).pow_eq_one,one_pow]
  refine ⟨?_,fun B => ?_⟩
  · simpa only [fftCode,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      Radix.magnitude hz h.cap k
  · let H := B+margin m A
    let t := Array.ofFn fun i : Fin L => (Digits.phase L (p*i.val)).eval H
    let y := Array.ofFn fun i : Fin L => (f i.val).eval H
    have ht (i : ℕ) : ‖unpack H (ZTransform.phase L t (1*i)) - z^i‖ ≤ stepSize H := by
      unfold t; rw [one_mul,ZTransform.phase,loadFn _ (Nat.mod_lt i hp)]
      have he : z^i = root L ^ (p*(i%L)) := by
        unfold z
        rw [← pow_mul,mul_comm p i,pow_mul,Digits.rootReduce hp i,← pow_mul,mul_comm]
      rw [he]
      exact (goodPhase hp (p*(i%L))).accurate H
    have hy (i : ℕ) (hi : i < 2^m) :
        ‖unpack H (load y (0+1*i)) - x i‖ ≤ 2*stepSize H := by
      unfold y; rw [one_mul,zero_add,loadFn _ hi,two_mul]
      exact ((h.good i hi).accurate H).trans (le_add_of_nonneg_right (small _))
    have he := ZTransform.error H L t y m 0 1 (by linarith [Nat.cast_nonneg (α:=ℝ) A] : 1 ≤ (A:ℝ)+1)
      hz hw ht h.cap hy k hk
    have hb := extraStep B (4^m*(A+2))
    push_cast at hb
    rw [show (A:ℝ)+2 = A+1+1 by ring] at hb
    simp only [fftCode,digitAt,shrinkEq B]
    exact rounded B (he.trans hb)

theorem sharedGood (p H : ℕ) (h : Signal (2^m) A f x) (hk : k < 2^m) :
    Good (shared m p A f H k) (Radix.dft m (root (2^m)^p) x k) :=
  Cached.storedGood (fftGood p h hk) H _ ((fftGood p h hk).accurate H)

end
end Rectangles.Analysis.Digits.Fast.Blue
