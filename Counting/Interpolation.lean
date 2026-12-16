import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Rectangles.Analysis.Spread
open Finset Polynomial
open scoped Classical

/-- Select one zero of the derivative in each open gap. -/
theorem rolleSet (S : Finset ℝ) (hs : S.Nonempty) (g g' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hz : ∀ x ∈ S, g x = 0) :
    ∃ T : Finset ℝ, T.card = S.card - 1 ∧ ∀ x ∈ T, g' x = 0 := by
  let D := S.erase (S.max' hs)
  have pick (x : ℝ) (hx : x ∈ D) :
      ∃ c, x < c ∧ (∀ y ∈ S, x < y → c < y) ∧ g' c = 0 := by
    obtain ⟨hne,h⟩ := mem_erase.mp hx
    let B := S.filter (x < ·)
    have hb : B.Nonempty := ⟨S.max' hs,mem_filter.mpr
      ⟨S.max'_mem hs,lt_of_le_of_ne (S.le_max' x h) hne⟩⟩
    obtain ⟨hm,hl⟩ := mem_filter.mp (B.min'_mem hb)
    obtain ⟨c,⟨hc,hu⟩,he⟩ := exists_hasDerivAt_eq_zero hl
      (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
      ((hz x h).trans (hz _ hm).symm) (fun x _ => hd x)
    exact ⟨c,hc,fun y hy hy' => hu.trans_le (B.min'_le y (mem_filter.mpr ⟨hy,hy'⟩)),he⟩
  choose! c hc using pick
  have inj : Set.InjOn c D := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact (ne_of_lt (((hc _ hx).2.1 y (mem_erase.mp hy).2 h).trans (hc _ hy).1) he).elim
    · exact h
    · exact (ne_of_lt (((hc _ hy).2.1 x (mem_erase.mp hx).2 h).trans (hc _ hx).1) he.symm).elim
  refine ⟨D.image c,by rw [card_image_of_injOn inj,card_erase_of_mem (S.max'_mem hs)],?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (hc _ hy).2.2

theorem leadingValue (m : ℕ) (f : ℕ → ℝ → ℝ) (hd : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    (p : ℝ[X]) (hp : p.natDegree ≤ m) (S : Finset ℝ) (hs : m < S.card)
    (he : ∀ x ∈ S, f 0 x = p.eval x) :
    ∃ y, f m y = p.coeff m * m.factorial := by
  induction m generalizing S p f with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp hs
    refine ⟨x,?_⟩
    rw [he x hx,show p.eval x = p.coeff 0 by
      conv => lhs; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),eval_C]]
    simp
  | succ m ih =>
    obtain ⟨T,ht,hz⟩ := rolleSet S (card_pos.mp (by omega))
      (fun x => f 0 x - p.eval x) (fun x => f 1 x - p.derivative.eval x)
      (fun x => (hd 0 x).sub (p.hasDerivAt x)) (fun x hx => sub_eq_zero.mpr (he x hx))
    obtain ⟨y,hy⟩ := ih (fun k => f (k+1)) (fun k => hd (k+1)) p.derivative
      ((natDegree_derivative_le p).trans (by omega)) T (by omega)
      (fun x hx => sub_eq_zero.mp (hz x hx))
    refine ⟨y,hy.trans ?_⟩
    rw [coeff_derivative,Nat.factorial_succ]
    push_cast
    ring

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

theorem lagrangeBound (hv : Set.InjOn v s) (x : ℝ) (f : ℕ → ℝ → ℝ)
    (hd : ∀ k y, HasDerivAt (f k) (f (k+1) y) y)
    {B : ℝ} (hb : ∀ y, |f s.card y| ≤ B) :
    |f 0 x - (Lagrange.interpolate s v (fun i => f 0 (v i))).eval x| ≤
      B * |(Lagrange.nodal s v).eval x| / (s.card.factorial : ℝ) := by
  let p := Lagrange.interpolate s v (fun i => f 0 (v i))
  let q := Lagrange.nodal s v
  have hp (i : ι) (hi : i ∈ s) : p.eval (v i) = f 0 (v i) :=
    Lagrange.eval_interpolate_at_node _ hv hi
  by_cases hx : x ∈ s.image v
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    change |f 0 (v i) - p.eval (v i)| ≤ _
    rw [hp i hi,sub_self,abs_zero,Lagrange.eval_nodal_at_node hi]
    simp
  have hn : q.eval x ≠ 0 := by
    rw [show q = Lagrange.nodal s v from rfl,Lagrange.eval_nodal]
    exact prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (fun h => hx (mem_image.mpr ⟨i,hi,h.symm⟩)))
  let c := (f 0 x - p.eval x)/q.eval x
  have hc : c * q.eval x = f 0 x - p.eval x := div_mul_cancel₀ _ hn
  have hdeg : p.degree < ↑s.card := Lagrange.degree_interpolate_lt _ hv
  have hdeg' : (p+C c*q).natDegree ≤ s.card := by
    refine natDegree_add_le _ _ |>.trans (max_le (natDegree_le_of_degree_le hdeg.le) ?_)
    exact (natDegree_mul_le).trans (by simp [q])
  have ht : s.card < (insert x (s.image v)).card := by
    rw [card_insert_of_notMem hx,card_image_of_injOn hv]; omega
  have hzero (y : ℝ) (hy : y ∈ insert x (s.image v)) : f 0 y = (p+C c*q).eval y := by
    rw [eval_add,eval_mul,eval_C]
    rcases mem_insert.mp hy with rfl|h
    · rw [hc]; ring
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [hp i hi,show q.eval (v i) = 0 from Lagrange.eval_nodal_at_node hi]
    ring
  obtain ⟨y,hy⟩ := leadingValue _ f hd _ hdeg' _ ht hzero
  have hmon : q.coeff s.card = 1 := by
    simpa [q] using (show q.Monic from Lagrange.nodal_monic).coeff_natDegree
  rw [coeff_add,coeff_eq_zero_of_degree_lt hdeg,coeff_C_mul,hmon,mul_one,zero_add] at hy
  have hp' : (0:ℝ) < s.card.factorial := by positivity
  have h := hb y
  rw [hy,abs_mul,abs_of_pos hp'] at h
  change |f 0 x - p.eval x| ≤ B * |q.eval x| / _
  rw [← hc,abs_mul,le_div_iff₀ hp',mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
end Rectangles.Analysis.Spread
