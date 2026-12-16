import FastBlockCore
import FastFieldCore
import FastLevelCorners
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}


theorem triangleCost (n : ℕ) (f : ℕ → ℕ → Counted VecZ)
    (hf : ∀ i j, (f i j).reads ≤ 3) : (triangle n f).reads ≤ n*(n*3) := by
  apply tabulateBound
  intro i hi
  exact (tabulateBound (f i) (i+1) 3 (fun j _ => hf i j)).trans
    (Nat.mul_le_mul_right _ hi)

theorem pyramidCost (n : ℕ) (f : ℕ → ℕ → ℕ → Counted VecZ)
    (hf : ∀ i j r, (f i j r).reads ≤ 3) : (pyramid n f).reads ≤ n*(n*(n*3)) := by
  apply tabulateBound
  intro i hi
  exact (triangleCost (i+1) (f i) (hf i)).trans
    (Nat.mul_le_mul hi (Nat.mul_le_mul_right 3 hi))

open Build

theorem leftIndex (q m : ℕ) (a : Fin 3) (e : Fin 2) (i j : Fin q) :
    (Build.code q m (a,.inl (e,i,j))).val = singRow q m a.val e.val i.val j.val := by
  rfl

theorem rightIndex (q m : ℕ) (a : Fin 3) (i j r : Fin m) :
    (Build.code q m (a,.inr (i,j,r))).val = regRow q m a.val i.val j.val r.val := by
  rfl

theorem singGeneric (q m : ℕ) (hq : 0 < q) (a : Fin 3) (e : Fin 2)
    {i j : ℕ} (hi : i < q) (hj : j < i+1) :
    singRow q m a.val e.val i j = (Build.code q m
      (a,.inl (e,⟨i%q,Nat.mod_lt _ hq⟩,⟨j%q,Nat.mod_lt _ hq⟩))).val := by
  have hj' : j < q := lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi
  simp only [leftIndex,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj']

theorem regGeneric (q m : ℕ) (hm : 0 < m) (a : Fin 3)
    {i j r : ℕ} (hi : i < m) (hj : j < i+1) (hr : r < j+1) :
    regRow q m a.val i j r = (Build.code q m (a,.inr
      (⟨i%m,Nat.mod_lt _ hm⟩,⟨j%m,Nat.mod_lt _ hm⟩,⟨r%m,Nat.mod_lt _ hm⟩))).val := by
  have hj' : j < m := lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi
  have hr' : r < m := lt_of_le_of_lt (Nat.le_of_lt_succ hr) hj'
  simp only [rightIndex,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj',Nat.mod_eq_of_lt hr']

theorem singRowEq (a : Fin 3) (e : Fin 2) {i j : ℕ} (hi : i < Q) (hj : j < i+1) :
    singRow Q D a.val e.val i j = (Build.code Q D (a,.inl (singIndex e i j))).val :=
  singGeneric Q D (Nat.zero_lt_of_lt hi) a e hi hj

theorem regRowEq (a : Fin 3) {i j r : ℕ} (hi : i < D) (hj : j < i+1) (hr : r < j+1) :
    regRow Q D a.val i j r = (Build.code Q D (a,.inr (regIndex i j r))).val :=
  regGeneric Q D (Nat.zero_lt_of_lt hi) a hi hj hr

end Rectangles.Analysis.Digits.Fast.Level
