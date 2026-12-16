import FastLevelExtract
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}


open Finset

def coeffCount (x : Pile) := (x.map fun v => v.2.size).sum

theorem countPile {h : ℕ} {x : Pile} (hx : Sized h x) : coeffCount x ≤ 94*h := by
  have he : coeffCount x = 94*x.length := by
    have hh := hx.2
    clear hx
    induction x with
    | nil => simp [coeffCount]
    | cons a t ih =>
      have ha := hh a (by simp)
      have ht := ih (fun v hv => hh v (List.mem_cons_of_mem _ hv))
      change a.2.size + coeffCount t = 94 * (t.length+1)
      rw [ha,ht,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  rw [he]
  exact Nat.mul_le_mul_left _ hx.1

def occupied (t : BankZ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range (t.getD i #[]).size, coeffCount ((t.getD i #[]).getD j [])

theorem partialBound {t : BankZ} {h n : ℕ} (ht : Bounded h t) (hn : n ≤ t.size) :
    occupied t n ≤ 94*h*capacity t := by
  rw [capacity,Finset.mul_sum]
  refine le_trans (b := occupied t t.size)
    (sum_le_sum_of_subset (range_mono hn)) ?_
  apply sum_le_sum
  intro i _
  refine le_trans (sum_le_sum fun j _ => countPile (ht i j)) ?_
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]
  
theorem scanOccupied (f : ℕ → RowZ → RowZ) {i n : ℕ} (hi : i ≤ n) :
    occupied (Line.scan #[] f i) (i+1) = occupied (Line.scan #[] f n) (i+1) := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih]
    unfold occupied
    apply sum_congr rfl
    intro j hj
    have hj' : j < (Line.scan #[] f n).size := by
      rw [scanSize]
      have := mem_range.mp hj
      omega
    rw [Line.scan]
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,ne_of_lt hj',ite_false]

theorem liveBuffers (hn : 2^32 ≤ N) (A : ℕ → Weights) (b k : ℕ) (w p : Bool) (R : ReadZ)
    (u v z : ℕ) :
    let t := build A b k N w p R
    u ≤ t.low.size → v ≤ t.mid.size → z ≤ t.high.size →
    occupied t.low u + occupied t.mid v + occupied t.high z ≤ 282*(393216*N) := by
  intro t hu hv hz
  obtain ⟨hl,hm,hh⟩ := depth A b k N w p R
  have h : total t ≤ 393216*N := totalBound hn A b k w p R
  unfold total at h
  have h1 := partialBound hl hu
  have h2 := partialBound hm hv
  have h3 := partialBound hh hz
  dsimp only [t] at *
  omega

end Rectangles.Analysis.Digits.Fast.Level
