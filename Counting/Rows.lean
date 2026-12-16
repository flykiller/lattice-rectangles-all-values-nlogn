import Fibers

noncomputable section
namespace Rectangles.Analysis
open Finset

def geom (u : ℂ) := u / (1-u)
def moment (u : ℂ) := u / (1-u)^2
def tail (T : ℕ) (u : ℂ) := u^T * geom u
def dotTail (T : ℕ) (u : ℂ) := u^T * ((T : ℂ)*geom u + moment u)

theorem rowPlain {u : ℂ} (hu : 1-u ≠ 0) (x : ℕ) :
    (∑ y ∈ range x, u^(y+1)) = geom u - (1+geom u)*u^(x+1) := by
  induction x with
  | zero => simp [geom]; field_simp; ring
  | succ x ih =>
    rw [sum_range_succ,ih,pow_succ u (x+1)]
    unfold geom
    field_simp
    ring

theorem rowWeighted {u : ℂ} (hu : 1-u ≠ 0) (x : ℕ) :
    (∑ y ∈ range x, ((x : ℂ)-y)*u^(y+1)) =
      ((x : ℂ)+1)*geom u - moment u*(1-u^(x+1)) := by
  induction x with
  | zero => simp [geom,moment]; field_simp; ring
  | succ x ih =>
    have he : (∑ y ∈ range (x+1), (((x+1 : ℕ) : ℂ)-y)*u^(y+1)) =
        (∑ y ∈ range x, ((x : ℂ)-y)*u^(y+1)) + ∑ y ∈ range (x+1), u^(y+1) := by
      rw [sum_range_succ,sum_range_succ (fun y => u^(y+1)),← add_assoc,← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro y _
        push_cast
        ring
      · push_cast; ring
    rw [he,ih,rowPlain hu,pow_succ u (x+1)]
    push_cast
    unfold geom moment
    field_simp
    ring

theorem smallPower {z : ℂ} (hz : ‖z‖ < 1) {b : ℕ} (hb : 0 < b) : ‖z^b‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz hb.ne'

theorem oneSub {u : ℂ} (hu : ‖u‖ < 1) : 1-u ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hu
  exact lt_irrefl _ hu

theorem rowClosed (w : Bool) {z : ℂ} (hz : ‖z‖ < 1) (p : Pair) (hb : 0 < p.2)
    (x : ℕ) :
    let a := z^p.1
    let b := z^p.2
    let c := z^(p.1+p.2)
    row w z p x =
      if w then ((p.1-p.2 : ℕ) : ℂ) *
        (geom b * (((x+1 : ℕ) : ℂ)*a^(x+1)) - moment b*(a^(x+1)-c^(x+1)))
      else geom b * a^(x+1) - (1+geom b)*c^(x+1) := by
  dsimp only
  have hu := oneSub (smallPower hz hb)
  have he (y : ℕ) : z ^ m p (x+1,y+1) = (z^p.1)^(x+1)*(z^p.2)^(y+1) := by
    simp only [m,pow_add,pow_mul]
  cases w
  · simp only [row,he,Bool.false_eq_true,ite_false,one_mul,← mul_sum,rowPlain hu,
      pow_add z p.1 p.2,mul_pow]
    ring
  · calc
      _ = ((p.1-p.2 : ℕ) : ℂ)*(z^p.1)^(x+1) *
          ∑ y ∈ range x, ((x : ℂ)-y)*(z^p.2)^(y+1) := by
        unfold row
        rw [mul_sum]
        apply sum_congr rfl
        intro y hy
        simp only [he,ite_true,gap,Nat.cast_mul,Nat.add_sub_add_right,
          Nat.cast_sub (le_of_lt (mem_range.mp hy))]
        ring
      _ = _ := by
        rw [rowWeighted hu,pow_add z p.1 p.2,mul_pow]
        simp only [ite_true,Nat.cast_add,Nat.cast_one]
        ring

theorem tailCriterion {f : ℕ → ℂ} {a : ℂ} {T : ℕ}
    (h : HasSum (fun n => f (n+T)) a) :
    HasSum (fun n => if T ≤ n then f n else 0) a := by
  apply (hasSum_nat_add_iff' T).mp
  rw [sum_eq_zero (fun x hx => ite_eq_right (not_le_of_gt (mem_range.mp hx))),sub_zero]
  simpa only [Nat.le_add_left,ite_true] using h

theorem geomTail {u : ℂ} (hu : ‖u‖ < 1) (T : ℕ) :
    HasSum (fun x : ℕ => if T ≤ x then u^(x+1) else 0) (tail T u) := by
  apply tailCriterion
  convert (hasSum_geometric_of_norm_lt_one hu).mul_left (u^T*u) using 1
  · funext x; rw [pow_succ,pow_add]; ring
  · unfold tail geom; rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 4000000 in
theorem geomMoment {u : ℂ} (hu : ‖u‖ < 1) (T : ℕ) :
    HasSum (fun x : ℕ => if T ≤ x then ((x+1 : ℕ) : ℂ)*u^(x+1) else 0) (dotTail T u) := by
  apply tailCriterion
  have he := (hasSum_nat_add_iff' 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hu)
  simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero] at he
  have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_norm_lt_one hu)
  rw [sum_range_one,pow_zero] at h0
  convert ((h0.mul_left (T : ℂ)).add he).mul_left (u^T) using 1
  · funext x
    rw [show x+T+1=T+(x+1) by omega,pow_add u T]
    push_cast
    ring
  · have hn := oneSub hu
    unfold dotTail geom moment
    field_simp; ring

/-- One direction and one cutoff in (4) and (5). -/
def layer (w : Bool) (z : ℂ) (p : Pair) (T : ℕ) : ℂ :=
  let a := z^p.1
  let b := z^p.2
  let c := z^(p.1+p.2)
  if w then ((p.1-p.2 : ℕ) : ℂ) *
    (geom b * dotTail T a - moment b*(tail T a-tail T c))
  else geom b * tail T a - (1+geom b)*tail T c

theorem sumRows (w : Bool) {z : ℂ} (hz : ‖z‖ < 1) (K : ℕ)
    (p : Pair) (hp : p ∈ (pairs K).toFinset) (T : ℕ) :
    HasSum (fun x => if T ≤ x then row w z p x else 0) (layer w z p T) := by
  simp only [List.mem_toFinset,memPairs] at hp
  have ha := smallPower hz (show 0 < p.1 by omega)
  have hc := smallPower hz (show 0 < p.1+p.2 by omega)
  cases w
  · convert ((geomTail ha T).mul_left (geom (z^p.2))).sub
      ((geomTail hc T).mul_left (1+geom (z^p.2))) using 1
    funext x
    by_cases h : T ≤ x <;> simp [h,rowClosed false hz p hp.1 x]
    rfl
  · convert (((geomMoment ha T).mul_left (geom (z^p.2))).sub
      (((geomTail ha T).sub (geomTail hc T)).mul_left (moment (z^p.2)))).mul_left
      ((p.1-p.2 : ℕ) : ℂ) using 1
    funext x
    by_cases h : T ≤ x <;> simp [h,rowClosed true hz p hp.1 x]
    rfl

theorem pieceClosed (K T : ℕ) (w : Bool) {z : ℂ} (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k, (piece K T w k : ℂ)*z^k) =
      ∑ p ∈ (pairs K).toFinset, layer w z p T := by
  rw [swapFiber K T w hz hz1]
  simp_rw [fiberSeries]
  exact (hasSum_sum fun p hp => sumRows w hz1 K p hp T).tsum_eq

#print axioms pieceClosed
end Rectangles.Analysis
