import CachedCode
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Line.Fixed Safe Level
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k : ℕ} {w p : Bool}


-- The index splits the same power into a radial part and a root of unity.
def radial (N i : ℕ) : Code := ⟨1,(Digits.Cached.binary (pointCode N 0) i).eval⟩
def exactPoint (N s i : ℕ) :=
  mul (radial N i) (Digits.phase (denominator N) ((s*i)%denominator N))

theorem pointValid (hn : 2 ≤ N) (s i : ℕ) :
    Good (exactPoint N s i) (safePoint N s ^ i) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hx : ‖safePoint N 0‖ ≤ 1 := ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
  have hg : Good (radial N i) (safePoint N 0 ^ i) := by
    refine ⟨?_,(Digits.Cached.binaryGood (Digits.pointGood hn 0) hx i).accurate⟩
    rw [norm_pow]
    simpa only [radial,Nat.cast_one] using pow_le_one₀ (norm_nonneg _) hx (n:=i)
  have he : safePoint N s ^ i =
      safePoint N 0 ^ i * root (denominator N) ^ ((s*i)%denominator N) := by
    rw [← rootReduce hm, safePoint,safePoint,pow_zero,mul_one,mul_pow,← pow_mul]
    rfl
  rw [he]
  exact hg.product (goodPhase hm _)

def makeColumn (l H : ℕ) (f : ℕ → Code) : Array VecZ :=
  Array.ofFn fun j : Fin l => (f j.val).eval H

theorem columnEq (l H : ℕ) (f : ℕ → Code) (hi : i < l) :
    (makeColumn l H f).getD i 0 = (f i).eval H := by
  simp [makeColumn,Array.getD,hi]

structure Bank where
  magnitudes : Array VecZ
  rotations : Array VecZ

def build (N k H : ℕ) : Bank :=
  let m := denominator N
  let t := H + extra 3
  ⟨makeColumn (k+1) t (radial N),makeColumn m t (Digits.phase m)⟩

def readPoint (N s H i : ℕ) (T : Bank) :=
  let u := T.magnitudes.getD i 0
  let v := T.rotations.getD ((s*i)%denominator N) 0
  Line.ZTransform.shrink (2^(extra 3+(H+extra 3))) (times u v)

theorem readEq (N s H : ℕ) (hi : i ≤ k) :
    readPoint N s H i (build N k H) = (exactPoint N s i).eval H := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  simp only [readPoint,build,columnEq _ _ _ (Nat.lt_succ_of_le hi),
    columnEq _ _ _ (Nat.mod_lt (s*i) hm)]
  rfl

theorem storage (N k H : ℕ) :
    (build N k H).magnitudes.size + (build N k H).rotations.size = k+1+grid N := by
  simp only [build,makeColumn,Array.size_ofFn]
  rfl

end Rectangles.Analysis.Digits.Fast.Single
