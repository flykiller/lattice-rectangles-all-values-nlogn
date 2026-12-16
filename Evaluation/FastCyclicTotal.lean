import FastCyclicCharge
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Finset
open Nodal (orders)
-- Each vector at prefix k+1 performs one sample per component.
-- Prefix zero contributes no comparisons. Both weight columns are built.
def allCost (price : Price) (n N : ℕ) :=
  ∑ _p : Bool, ∑ d ∈ Icc 1 2, ∑ a ∈ range (precision N+1),
    ∑ i ∈ range (514*Short.radius N+1), ∑ j ∈ range (514*Short.radius N+1),
      ∑ k ∈ range N.sqrt, ∑ t ∈ range n,
        itemCost price n N d (coord n N a i j (k+1) t)

variable {price : Price}

theorem allBound (hn : n = orders) (hp : Allowed price (limit n N) n m) :
    allCost price n N ≤ touches n N hn * ((3*limit n N+1)*m) := by
  have hn' : 0 < n := hn.symm ▸ Fixed.sizePos
  let c := (3*limit n N+1)*m
  calc
    _ ≤ ∑ _p : Bool, ∑ _d ∈ Icc 1 2, ∑ _a ∈ range (precision N+1),
          ∑ _i ∈ range (514*Short.radius N+1), ∑ _j ∈ range (514*Short.radius N+1),
            ∑ _k ∈ range N.sqrt, ∑ _t ∈ range n, c := by
      unfold allCost
      refine sum_le_sum fun p _ => sum_le_sum fun d _ => sum_le_sum fun a ha =>
        sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
          sum_le_sum fun t _ => ?_
      have hx := coordCap hn' (Nat.le_of_lt_succ (mem_range.mp ha))
        (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
        (Nat.succ_le_of_lt (mem_range.mp hk)) t
      exact itemBound (entryFits hx) hp d
    _ = 4*(precision N+1)*(widthA N)^2*N.sqrt*n*c := by
      simp only [sum_const,card_range,smul_eq_mul,show (univ : Finset Bool).card = 2 by decide,
        show (Icc 1 2 : Finset ℕ).card = 2 by decide,widthA,show Short.radius N = Line.rad N by rfl]
      ring
    _ ≤ _ := by
      rw [touchesEq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

-- The price of a comparison may include any fixed polynomial in P.
def totalFactor (n r k : ℕ) :=
  (80*515^2*n*(10*(k+1))^(k+1))*((3*coefficient n+1)*r)

theorem polynomial (hn : n = orders) (hN : 2^32 ≤ N)
    (hp : Allowed price (limit n N) n (r*(precision N+1)^k)) :
    allCost price n N ≤ totalFactor n r k * N := by
  have hc : 3*limit n N+1 ≤ (3*coefficient n+1)*(precision N+1) := by
    have := linear n N
    rw [add_mul,mul_assoc,mul_add (coefficient n)]
    omega
  calc
    _ ≤ _ := allBound hn hp
    _ ≤ touches n N hn * (((3*coefficient n+1)*(precision N+1))*(r*(precision N+1)^k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = touches n N hn * (precision N+1)^(k+1) * ((3*coefficient n+1)*r) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (totalBound n N (k+1) hn hN)).trans_eq (by
      unfold totalFactor; ring)

theorem comparisons (hn : n = orders) (hN : 2^32 ≤ N) :
    allCost (fun _ _ => 1) n N ≤ totalFactor n 1 0 * N :=
  polynomial hn hN (fun _ _ => by simp)

theorem totalRequested (hn : n = orders) (hN : 2^32 ≤ N) :
    allCost requested n N ≤ totalFactor n (coefficient n+3) 1 * N := by
  apply polynomial hn hN
  intro u h
  refine (requestedBound _ _ u h).trans ?_
  have := linear n N
  rw [pow_one,add_mul,mul_add (coefficient n)]
  omega

