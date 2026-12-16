import WideGroups

namespace Rectangles.Analysis.Spread.TwoPass
open Line FastSieve
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

-- Two Euclidean reductions per stage. The zero-fuel case is reached
-- with first argument zero on every actual call.
def euclid : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k+1, a, b =>
    if a = 0 then b else
    let r := b%a
    if r = 0 then a else euclid k (a%r) r

theorem shrinkRemainder {a r : ℕ} (hr : 0 < r) (ha : r < a) :
    2*(a%r) ≤ a := by
  by_cases h : 2*r ≤ a
  · have := Nat.mod_lt a hr
    omega
  · rw [Nat.mod_eq_sub_mod ha.le,Nat.mod_eq_of_lt (by omega : a-r < r)]
    omega

theorem euclidEq (k a b : ℕ) (h : a < 2^k) : euclid k a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have : a = 0 := by omega
    rw [this,euclid,Nat.gcd_zero_left]
  | succ k ih =>
    by_cases hz : a = 0
    · subst a; simp [euclid]
    rw [euclid,ite_eq_right hz,Nat.gcd_rec a b]
    dsimp only
    by_cases hr : b%a = 0
    · rw [ite_eq_left hr,hr,Nat.gcd_zero_left]
    · rw [ite_eq_right hr,Nat.gcd_rec (b%a) a]
      apply ih
      have := shrinkRemainder (Nat.pos_of_ne_zero hr) (Nat.mod_lt b (Nat.pos_of_ne_zero hz))
      rw [pow_succ] at h
      omega

def fastRow (N : ℕ) (r : Array ℤ) (s : Meter VecZ) (p : Pair) :=
  let g := euclid (precision N+1) p.1 (p.1+p.2)
  let v := r.getD p.1 0 * (↑((p.1-p.2)*g):ℤ) / (denom p:ℤ)
  addAt g (v,0) s

def fastScan (N : ℕ) (u : Array ℤ) :=
  let K := N.sqrt
  let r := tails K u
  (pairs (2*K-1)).foldl (fastRow N r)
    (⟨Array.replicate (2*K) (0,0),2*K*K+2*K⟩ : Meter VecZ)

def fastGroups (N : ℕ) (u : Array ℤ) :=
  let r := fastScan N u
  let D := (2:ℤ)^groupGuard N
  let size := 2*N.sqrt
  let extra := 2*(precision N+1)*(pairs (size-1)).length
  (⟨Array.ofFn (fun j : Fin size => ZTransform.shrink D (ZTransform.load r.data j.val)),
     r.ticks+size+extra⟩ : Meter VecZ)

theorem fastScanEq (N : ℕ) (u : Array ℤ) : fastScan N u = groupScan N.sqrt u := by
  let r := tails N.sqrt u
  have aux (ps : List Pair) (s : Meter VecZ) (hs : ∀ p ∈ ps, p.1 < 2^(precision N+1)) :
      ps.foldl (fastRow N r) s =
      ps.foldl (fun z p => addAt (Nat.gcd p.1 (p.1+p.2)) (portion r p) z) s := by
    induction ps generalizing s with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,List.foldl_cons,ih _ (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
      simp only [fastRow,euclidEq _ _ _ (hs p (by simp)),portion,numer]
  apply aux
  intro p hp
  obtain ⟨_,_,hh⟩ := (memPairs _ _).mp hp
  have hb : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have := Nat.sqrt_le_self N
  rw [pow_succ]
  omega

theorem fastSpec (N : ℕ) (u : Array ℤ) :
    (fastGroups N u).data = (makeGroups N u).data ∧
    (fastGroups N u).ticks ≤ (makeGroups N u).ticks + 8*N*(precision N+1) := by
  have hh : (pairs (2*N.sqrt-1)).length ≤ 4*N := by
    rw [← List.toFinset_card_of_nodup (uniquePairs _)]
    exact directionCount N
  simp only [fastGroups,makeGroups,fastScanEq,true_and,Nat.add_le_add_iff_left]
  exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)

end Rectangles.Analysis.Spread.TwoPass
