import FastDirectValid
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

structure Four where
  a0 : Online.Ready
  a1 : Online.Ready
  b0 : Online.Ready
  b1 : Online.Ready

def setup (N b : ℕ) (R : ReadZ) : Four :=
  ⟨RegData.prepare N b R false false,RegData.prepare N b R false true,
    RegData.prepare N b R true false,RegData.prepare N b R true true⟩

def select (z : Four) (w p : Bool) :=
  if w then (if p then z.b1 else z.b0) else (if p then z.a1 else z.a0)

theorem selectEq (N b : ℕ) (R : ReadZ) (w p : Bool) :
    select (setup N b R) w p = RegData.prepare N b R w p := by
  cases w <;> cases p <;> rfl

def query (z : Four) (s l r : ℕ) (w p : Bool) : Fraction :=
  checked l r (fun _ => Online.query (select z w p) s l r)

theorem direct {R : ReadZ} (hn : 2^32 ≤ N) (hR : onValid N (reader b R)) :
    let z := setup N b R
    ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
      let a := Direct.query z s l r w p
      0 < a.den ∧ (l > r → Series.val a = 0) ∧
      ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
        (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 := by
  intro z s l r hs hl hr w p
  dsimp only [z,Direct.query,checked]
  split
  · next h =>
    rw [selectEq]
    refine ⟨(normalize _).1,fun hlr => (Nat.not_lt_of_ge h hlr).elim,?_⟩
    rw [(normalize _).2]
    have he := querySpec hn hR w p s l r hs hr
    rw [Safe.sums,Tree.exactInterval _ _ hl] at he
    exact eighth (by omega) (norm_nonneg _) he w
  · next h =>
    have hz : Series.val ⟨0,0,1⟩ = 0 := by simp [Series.val,Complex.ext_iff]
    simp [hz,Rectangles.Paper.T06.sum,Finset.Icc_eq_empty_of_lt (by omega : r < l)]

