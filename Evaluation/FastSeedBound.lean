import FastSeedBank
import FastPrecisionBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Line.ZTransform
open TransferWidth (Scalar)
variable {L E : ℕ} {u : VecZ} {x D : ℤ}

theorem roundWithin (hd : 0 ≤ D) (hx : |x| ≤ 2^L*D) : Scalar L (nearest x D) := by
  rcases hd.eq_or_lt with h|h
  · subst D
    simpa [nearest] using scalarZero L
  have hh : 0 < 2*D := by omega
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [Scalar,CyclicRow.Width.Small,nearest,abs_le,Int.le_ediv_iff_mul_le hh,
    Int.ediv_le_iff_le_mul hh]
  constructor <;> linarith

theorem shrinkWithin (hu : Bounded L u) (hD : 0 < D) : Bounded L (shrink D u) := by
  have h : (2:ℤ)^L ≤ 2^L*D := le_mul_of_one_le_right (by positivity) (by omega)
  exact ⟨roundWithin hD.le (le_trans hu.1 h),roundWithin hD.le (le_trans hu.2 h)⟩

theorem absSquare (x : ℤ) : |x| ≤ x^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hh : 1 ≤ |x| := by have := abs_pos.mpr hx; omega
  rw [← sq_abs, pow_two]
  exact le_mul_of_one_le_left (abs_nonneg _) hh

/-- This output bound is independent of the accuracy of the phase evaluation.
    It is not a bound for the work used to obtain that phase. -/
theorem reciprocalWidth (B H : ℕ) (u : VecZ) :
    Bounded (H+B) (Digits.recipZ B H u) := by
  have hd := add_nonneg (sq_nonneg u.1) (sq_nonneg u.2)
  have f (x : ℤ) (hx : |x| ≤ u.1^2+u.2^2) :
      Scalar (H+B) (nearest (x*2^(H+B)) (u.1^2+u.2^2)) := by
    apply roundWithin hd
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℤ)^(H+B)),mul_comm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  exact ⟨f _ ((absSquare _).trans (le_add_of_nonneg_right (sq_nonneg _))),
    f _ (by rw [abs_neg]; exact (absSquare _).trans (le_add_of_nonneg_left (sq_nonneg _)))⟩

theorem invWidth (v : Code) (a : ℕ) : Bounded (2*a+4) ((Digits.inv 1 v).eval a) := by
  have h : extra (2*1*1) = 4 := by decide
  exact (reciprocalWidth a (a+extra (2*1*1)) _).up (by omega)

theorem rootsWidth (n a : ℕ) (i : Fin n) : Bounded (2*a+4) (Interp.roots n a)[i] := by
  change Bounded (2*a+4) (Interp.roots n a)[i.val]
  rw [Interp.roots,Vector.getElem_ofFn]
  exact invWidth (Digits.phase n i.val) a

theorem arcAcc (b D j : ℕ) :
    let t := Seeds.arc b D j
    |t.sign| = 1 ∧ |t.acc| ≤ (j:ℤ)*D := by
  induction j with
  | zero => simp [Seeds.arc]
  | succ j ih =>
    let t := Seeds.arc b D j
    let r := D/(t.power*(2*j+1))
    have hr : (r:ℤ) ≤ D := by exact_mod_cast Nat.div_le_self D (t.power*(2*j+1))
    have hh : |t.sign| = 1 := ih.1
    change |(Seeds.arc b D (j+1)).sign| = 1 ∧ |(Seeds.arc b D (j+1)).acc| ≤ _
    have he : (Seeds.arc b D (j+1)).acc = t.acc + t.sign*r := by
      simp only [Seeds.arc,Nat.fold_succ,t,r]
    constructor
    · simpa only [Seeds.arc,Nat.fold_succ,abs_neg,t] using hh
    · rw [he,Nat.cast_succ,add_mul,one_mul]
      refine (abs_add_le _ _).trans (add_le_add ih.2 ?_)
      rw [abs_mul,hh,one_mul,abs_of_nonneg (by positivity)]
      exact hr

theorem piInteger (k : ℕ) : Scalar (3*k+3) (Seeds.piNum k) := by
  have h (b : ℕ) : Scalar (k+2*k) (Seeds.arc b (2^(2*k)) k).acc := by
    have hh : (k:ℤ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    rw [Scalar,CyclicRow.Width.Small,pow_add]
    refine (arcAcc b (2^(2*k)) k).2.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have h4 : Scalar 2 4 := by unfold Scalar CyclicRow.Width.Small; decide
  exact (h4.prod ((h 2).sum (h 3))).up (by omega)

theorem piWidth (a : ℕ) : Bounded (3*a+21) (Series.piCode.eval a) := by
  have h : Bounded (3*(a+6)+3) (Seeds.piNum (a+6),0) := ⟨piInteger _,scalarZero _⟩
  exact (shrinkWithin h (by positivity : 0 < (2:ℤ)^(a+12))).up (by omega)

theorem codeProduct {v w : Code} {a : ℕ}
    (hv : Bounded L (v.eval (a+extra (v.bound+w.bound+1))))
    (hw : Bounded E (w.eval (a+extra (v.bound+w.bound+1)))) :
    Bounded (L+E+1) ((Digits.mul v w).eval a) := by
  unfold Digits.mul
  dsimp only
  exact shrinkWithin (hv.times hw) (by positivity)

theorem piTwice (a : ℕ) : Bounded (4*a+43) ((Digits.mul (num 2) Series.piCode).eval a) := by
  have hn : Bounded (1+(a+5)) ((num 2).eval (a+5)) :=
    ⟨(scalarPowTwo 1).prod (scalarPowTwo _),scalarZero _⟩
  exact (codeProduct (v:=num 2) (w:=Series.piCode) (a:=a) hn (piWidth (a+5))).up (by omega)

theorem codeProductAt {v w : Code} {a g : ℕ} (hg : extra (v.bound+w.bound+1) = g)
    (hv : Bounded L (v.eval (a+g))) (hw : Bounded E (w.eval (a+g))) :
    Bounded (L+E+1) ((Digits.mul v w).eval a) := by
  subst g
  exact codeProduct hv hw

theorem commonWidth (N a : ℕ) : Bounded (6*a+84) ((Regular.common N).eval a) := by
  let t := num (9*Level.denominator N*Level.denominator N)
  have he : extra (2*4+1+1) = 6 := by decide
  have hh := codeProductAt (v:=Digits.mul (num 2) Series.piCode) (w:=Digits.inv 1 t)
    (a:=a) (g:=6) he (piTwice (a+6)) (invWidth t (a+6))
  exact hh.up (by omega)

theorem preparedTables {L n N a b : ℕ} {v : Fin n → VecZ}
    (hn : n ≤ L) (ha : 6*a+84 ≤ L) (hb : b ≤ L) (hv : ∀ i, Bounded L (v i)) :
    Tables L n a b ((Regular.common N).eval a) v (Interp.roots n a) :=
  ⟨hn,(commonWidth N a).up ha,hv,fun i => (rootsWidth n a i).up (by omega),by omega,hb⟩

theorem bankBuilt (n N a b : ℕ) (v : Fin n → VecZ) :
    bank n N a b ((Regular.common N).eval a) v (Interp.roots n a) = Regular.build n N a b v := rfl

#print axioms preparedTables
#print axioms bankBuilt
#print axioms rootsWidth
#print axioms commonWidth
end Rectangles.Analysis.Digits.Fast.RegularCount
