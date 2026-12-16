import FastRegTrace
import FastFractionBounds
import Mathlib.Data.Nat.Choose.Bounds

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Interp (Ball)
open Regular (natZ)
open TransferWidth (Fr Scalar)
variable {L D E n i : ℕ} {a b x y u t : Ball}

structure Fits (L : ℕ) (x : Ball) : Prop where
  frac : Fr L x.out
  cap : x.cap ≤ 2^L

theorem Fits.up (h : Fits D x) (le : D ≤ E) : Fits E x :=
  ⟨h.frac.up le, h.cap.trans (Nat.pow_le_pow_right (by decide) le)⟩

theorem fitsNat (h : n ≤ 2^L) : Fits L (natZ n) := by
  have hn : Scalar L (n : ℤ) := by
    rw [Scalar, CyclicRow.Width.Small, abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have hz : Scalar L 0 := by rw [Scalar, CyclicRow.Width.Small, abs_zero]; positivity
  have ho : Scalar L 1 := one_le_pow₀ (by decide)
  exact ⟨⟨hn, hz, ho, by change (0 : ℤ) < 1; decide⟩, h⟩

theorem opFits (op : Op) (ha : Fits D a) (hb : Fits E b) :
    Fits (D+E+2) (op.apply a b) := by
  cases op with
  | plus =>
    refine ⟨(ha.frac.add hb.frac).up (by omega), ?_⟩
    change a.cap + b.cap ≤ _
    have h₁ := (ha.up (show D ≤ D+E by omega)).cap
    have h₂ := (hb.up (show E ≤ D+E by omega)).cap
    rw [pow_add _ (D+E)]
    omega
  | product =>
    refine ⟨(ha.frac.mul hb.frac).up (by omega), ?_⟩
    change 3 * a.cap * b.cap ≤ _
    rw [mul_assoc, pow_add _ (D+E), pow_add, mul_comm _ (2^2)]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul ha.cap hb.cap)

def PairFits (L : ℕ) (p : ℤ × ℤ) := Scalar L p.1 ∧ Scalar L p.2 ∧ Scalar L (p.1 * p.2)

theorem PairFits.up {p : ℤ × ℤ} (h : PairFits D p) (le : D ≤ E) : PairFits E p :=
  ⟨h.1.up le, h.2.1.up le, h.2.2.up le⟩

theorem pair {r s : ℤ} (hr : Scalar D r) (hs : Scalar E s) :
    PairFits (D+E+2) (r,s) :=
  ⟨hr.up (by omega), hs.up (by omega), (hr.prod hs).up (by omega)⟩

theorem pairsFit (op : Op) (ha : Fits D a) (hb : Fits E b) :
    ∀ p ∈ op.pairs a b, PairFits (D+E+2) p := by
  have ca : Interp.canonical a.out = a.out := by
    rw [Interp.canonical, ite_eq_right ha.frac.pos.ne', ite_eq_right (not_lt.mpr ha.frac.pos.le)]
  have cb : Interp.canonical b.out = b.out := by
    rw [Interp.canonical, ite_eq_right hb.frac.pos.ne', ite_eq_right (not_lt.mpr hb.frac.pos.le)]
  intro p hp
  cases op with
  | plus =>
    simp only [Op.pairs, ca, cb, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact pair ha.frac.re hb.frac.den
    · exact (pair hb.frac.re ha.frac.den).up (by omega)
    · exact pair ha.frac.im hb.frac.den
    · exact (pair hb.frac.im ha.frac.den).up (by omega)
    · exact pair ha.frac.den hb.frac.den
  | product =>
    simp only [Op.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact pair ha.frac.re hb.frac.re
    · exact pair ha.frac.im hb.frac.im
    · exact pair ha.frac.re hb.frac.im
    · exact pair ha.frac.im hb.frac.re
    · exact pair ha.frac.den hb.frac.den

namespace Expr

def Inputs (L : ℕ) : Expr → Prop
  | .input x => Fits L x
  | .node _ a b => a.Inputs L ∧ b.Inputs L

/-- All partial sums, powers, and single summands, including their error caps. -/
def AllFit (L : ℕ) : Expr → Prop
  | .input x => Fits L x
  | .node op a b => a.AllFit L ∧ b.AllFit L ∧ Fits L (op.apply a.run b.run)

theorem AllFit.up {e : Expr} (h : e.AllFit D) (le : D ≤ E) : e.AllFit E := by
  induction e with
  | input => exact Fits.up h le
  | node op a b ha hb =>
    rw [AllFit] at h ⊢
    exact ⟨ha h.1, hb h.2.1, h.2.2.up le⟩

theorem AllFit.result {e : Expr} (h : e.AllFit L) : Fits L e.run := by
  cases e with
  | input => exact h
  | node op a b => rw [AllFit] at h; exact h.2.2

def width (L k : ℕ) := L + (L+2)*k

theorem bound {e : Expr} (h : e.Inputs L) :
    e.AllFit (width L e.work) ∧ ∀ p ∈ e.trace, PairFits (width L e.work) p := by
  induction e with
  | input x =>
    simp only [work, width, Nat.mul_zero, Nat.add_zero, AllFit, trace, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact h
  | node op a b ha hb =>
    rw [Inputs] at h
    obtain ⟨al, at'⟩ := ha h.1
    obtain ⟨bl, bt⟩ := hb h.2
    have eq : width L (a.work + b.work + 1) = width L a.work + width L b.work + 2 := by
      unfold width
      ring
    rw [work, eq, AllFit, trace]
    refine ⟨⟨al.up (by omega), bl.up (by omega), opFits op al.result bl.result⟩, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · rcases List.mem_append.mp hp with hp|hp
      · exact (at' _ hp).up (by omega)
      · exact (bt _ hp).up (by omega)
    · exact pairsFit op al.result bl.result p hp

end Expr
end Rectangles.Analysis.Digits.Fast.RegularCount

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Interp (Ball)
open Regular (natZ)
variable {L n : ℕ} {x y u t : Ball} {data : Array Ball} {v : Array ℕ}

/-- Only entries read by the loop need to satisfy the width hypotheses.
    A term with i = k = n - 1 also uses the last moment at index n. -/
structure Ready (L n : ℕ) (data : Array Ball) (v : Array ℕ) (x y u t : Ball) : Prop where
  start : Fits L x
  step : Fits L y
  weight : Fits L u
  slope : Fits L t
  coefficients : ∀ k < n, Fits L (data.getD k (natZ 0))
  moments : ∀ i ≤ n, v.getD i 0 ≤ 2^L

namespace Expr

theorem power_inputs (hx : Fits L x) (k : ℕ) : (power x k).Inputs L := by
  induction k with
  | zero => exact fitsNat (Nat.one_le_two_pow)
  | succ k ih => rw [power, Inputs]; exact ⟨ih, hx⟩

theorem sum_inputs {f : ℕ → Expr} (h : ∀ k < n, (f k).Inputs L) : (sum f n).Inputs L := by
  induction n with
  | zero => exact fitsNat (Nat.zero_le _)
  | succ k ih =>
    rw [sum, Inputs]
    exact ⟨ih (fun i hi ↦ h i (by omega)), h k (by omega)⟩

theorem inputs (h : Ready L n data v x y u t) :
    (loop n data v x y u t).Inputs (max L n) := by
  have hl := le_max_left L n
  have hv (i : ℕ) (hi : i ≤ n) := (fitsNat (h.moments i hi)).up hl
  apply sum_inputs
  intro k hk
  rw [Inputs]
  refine ⟨(h.coefficients k hk).up hl, ?_⟩
  apply sum_inputs
  intro i hi
  have hc := (fitsNat (Nat.choose_le_two_pow k i)).up (hk.le.trans (le_max_right L n))
  simp only [term, Inputs]
  exact ⟨⟨⟨power_inputs (h.step.up hl) _, power_inputs (h.start.up hl) _⟩, hc⟩,
    ⟨⟨h.weight.up hl, hv i (by omega)⟩, ⟨h.slope.up hl, hv (i+1) (by omega)⟩⟩⟩

end Expr

/-- Uniform in the values of the coefficients and both phase inputs.
    For fixed n the width is affine in max L n. -/
def seriesWidth (n L : ℕ) := Expr.width (max L n) (outer n)

theorem seriesBound (h : Ready L n data v x y u t) :
    let e := Expr.loop n data v x y u t
    let W := seriesWidth n L
    e.run = Regular.series n data v x y u t ∧
    e.trace.length = 5 * outer n ∧ e.AllFit W ∧
    (∀ p ∈ e.trace, PairFits W p) ∧ Fits W (Regular.series n data v x y u t) := by
  have hb := Expr.bound (Expr.inputs h)
  rw [Expr.loop_work] at hb
  exact ⟨Expr.loop_run .., Expr.loop_trace .., hb.1, hb.2,
    (Expr.loop_run ..) ▸ hb.1.result⟩

theorem width128 (L : ℕ) :
    seriesWidth 128 L = 757057 * max L 128 + 1514112 := by
  have h : outer 128 = 757056 := by have := cost128; omega
  rw [seriesWidth, Expr.width, h]
  ring

#print axioms seriesBound
#print axioms width128
end Rectangles.Analysis.Digits.Fast.RegularCount
