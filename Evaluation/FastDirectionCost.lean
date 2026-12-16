import FastDirectionTable
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}


def input (a b : ℕ) := (Catalogue.points b (2*a+2)).map (shift a)

def prepare (a b : ℕ) : Build.Run (Array VecZ) :=
  let v := input a b
  let t := Build.arrange (fun x y => Box.leSlope y.1 y.2 x) (Nat.clog 2 v.length) v
  ⟨t.out.toArray,t.cost + v.length + t.out.length⟩

def computed (a b : ℕ) := (prepare a b).out

theorem computedEq : computed = table := by
  funext a b
  have he := Build.arrangeSpec (fun x y : VecZ => Box.leSlope y.1 y.2 x)
    (Nat.clog 2 (input a b).length) (input a b) (Nat.le_pow_clog (by decide) _)
  simp only [computed,prepare,he.1]
  rfl

theorem lengthEq (a b : ℕ) : (input a b).length = (directions a b).card := by
  rw [input,List.length_map,(Catalogue.pointsPerm _ _).length_eq,length_toList,gridCard,
    directions,card_product,Int.card_Icc,Int.card_Icc]
  congr 1 <;> omega

theorem pageCost (hn : 2^32 ≤ N) (hs : (gridBox a b).card ≤ 192*Line.rad N^2) :
    (prepare a b).cost ≤ (12*precision N+10)*((gridBox a b).card+1) := by
  obtain ⟨hc,hd,_⟩ := Build.sizeDepth hn hs
  rw [← lengthEq] at hc hd
  have hh := Build.arrangeSpec (fun x y : VecZ => Box.leSlope y.1 y.2 x)
    (Nat.clog 2 (input a b).length) (input a b) (Nat.le_pow_clog (by decide) _)
  have he := hh.2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hd) 1) hc) 1)
  simp only [prepare,hh.1,List.length_mergeSort]
  linarith only [he,hc,Nat.zero_le (precision N),Nat.zero_le (gridBox a b).card]

noncomputable def work (N : ℕ) :=
  ∑ z ∈ shapeCodes N, (prepare (2^z.1) (2^z.2)).cost

theorem workBound (hn : 2^32 ≤ N) : work N ≤ 19300000*N := by
  let P := 2*precision N+69
  let R := Line.rad N
  have hr : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hp : precision N ≤ 10*R := by
    have hh := Nat.lt_two_pow_self (n:=(precision N+9)/10)
    change (precision N+9)/10 < R at hh
    omega
  have hm : dimCount N ≤ P := by unfold dimCount P; omega
  have hx : 12*precision N+10 ≤ 1000*R^4 := by
    have hh := Nat.pow_le_pow_right hr (show 1 ≤ 4 by decide)
    rw [pow_one] at hh
    omega
  have hy : 192*R^2+1 ≤ 193*R^2 := by
    have hh : 1 ≤ R^2 := one_le_pow₀ hr
    omega
  have hk : P*R^3 ≤ 10*N.sqrt := leafDamping hn
  calc
    work N ≤ ∑ _z ∈ shapeCodes N, (12*precision N+10)*(192*R^2+1) := by
      refine sum_le_sum fun z hz => ?_
      have hs := (mem_filter.mp hz).2
      exact (pageCost hn hs).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs 1))
    _ ≤ P^2*((1000*R^4)*(193*R^2)) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul ((shapeCard N).trans (Nat.pow_le_pow_left hm 2)) (Nat.mul_le_mul hx hy)
    _ = 193000*(P*R^3)^2 := by ring
    _ ≤ 193000*(10*N.sqrt)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
    _ = 19300000*(N.sqrt*N.sqrt) := by ring
    _ ≤ 19300000*N := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

