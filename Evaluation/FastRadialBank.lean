import FastRadialWidth
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Line.ZTransform Seeds
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n : ℕ} {w p : Bool}

open Safe Far Level Single
def direct (N i : ℕ) : Code := ⟨1,fun H => value H (index N i) (den N)⟩
def model (N i : ℕ) : Code :=
  if index N i < den N then direct N i else Single.radial N i

theorem directGood (hn : 2 ≤ N) (hi : index N i < den N) :
    Good (direct N i) (safePoint N 0 ^ i) := by
  have hx : ‖safePoint N 0‖ ≤ 1 := ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
  constructor
  · rw [norm_pow]
    simpa only [direct,Nat.cast_one] using pow_le_one₀ (norm_nonneg _) hx (n:=i)
  · intro H
    rw [← targetEq]
    exact correct H hi

theorem modelGood (hn : 2 ≤ N) (i : ℕ) : Good (model N i) (safePoint N 0 ^ i) := by
  rw [model]
  split
  · exact directGood hn (by assumption)
  · have hx : ‖safePoint N 0‖ ≤ 1 := ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
    refine ⟨?_,(Digits.Cached.binaryGood (Digits.pointGood hn 0) hx i).accurate⟩
    rw [norm_pow]
    simpa only [Single.radial,Nat.cast_one] using pow_le_one₀ (norm_nonneg _) hx (n:=i)

def reference (N k H : ℕ) : Single.Bank :=
  let t := H + extra 3
  ⟨makeColumn (k+1) t (model N),RootBank.table (denominator N) t⟩

def build (N k H : ℕ) : Single.Bank :=
  let t := H + extra 3
  ⟨makeColumn (k+1) t (direct N),RootBank.table (denominator N) t⟩

theorem buildEq (hn : 2^32 ≤ N) (H : ℕ) :
    build N N.sqrt H = reference N N.sqrt H := by
  unfold build reference makeColumn
  dsimp only
  congr 2
  funext j
  rw [model,ite_eq_left (indexLt hn (Nat.le_of_lt_succ j.isLt))]

def exactPoint (N s i : ℕ) :=
  mul ⟨1,(model N i).eval⟩ (RootBank.splitPhase (denominator N) ((s*i)%denominator N))

theorem pointValid (hn : 2 ≤ N) (s i : ℕ) :
    Good (exactPoint N s i) (safePoint N s ^ i) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hg : Good ⟨1,(model N i).eval⟩ (safePoint N 0 ^ i) := by
    refine ⟨?_,(modelGood hn i).accurate⟩
    rw [norm_pow,Nat.cast_one]
    exact pow_le_one₀ (norm_nonneg _) ((Digits.pointNorm hn 0).1.trans_lt (Digits.pointNorm hn 0).2).le
  have he : safePoint N s ^ i =
      safePoint N 0 ^ i * root (denominator N) ^ ((s*i)%denominator N) := by
    rw [← rootReduce hm, safePoint,safePoint,pow_zero,mul_one,mul_pow,← pow_mul]
    rfl
  rw [he]
  exact hg.product (RootBank.splitGood hm _)

theorem readEq (N s H : ℕ) (hi : i ≤ k) :
    readPoint N s H i (reference N k H) = (exactPoint N s i).eval H := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  simp only [readPoint,reference,columnEq _ _ _ (Nat.lt_succ_of_le hi),RootBank.tableEq _ (Nat.mod_lt (s*i) hm)]
  rfl
