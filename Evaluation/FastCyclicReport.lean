import FastCyclicMeter
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

open Finset
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

def measured (f : Measured Series.Fraction → ℕ) (n N : ℕ) :=
  ∑ _p : Bool, ∑ d ∈ Icc 1 2, ∑ a ∈ range (precision N+1),
    ∑ i ∈ range (514*Short.radius N+1), ∑ j ∈ range (514*Short.radius N+1),
      ∑ k ∈ range N.sqrt, ∑ t ∈ range n, f (sampleM n N a i j d (k+1) t)

theorem measuredBound (hn : n = orders) (hN : 2^32 ≤ N) :
    measured Measured.count n N ≤ totalFactor n 1 0 * N ∧
    measured Measured.bits n N ≤ totalFactor n (coefficient n+3) 1 * N := by
  simp only [measured,sampleMEq]
  exact ⟨comparisons hn hN,totalRequested hn hN⟩

theorem stored (hn : n = orders) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N)
    (hk : k ≤ N.sqrt) (hd : d = 1 ∨ d = 2) (p : Bool) (s : Fin n) :
    let T := tables n N d hn
    let V := Series.fetch (if p then T.weighted else T.plain) ⟨a,i,j,k⟩
    fits (Words.rowSigned N) (V (Fin.cast hn s)) := by
  have ht : (if p then (tables n N d hn).weighted else (tables n N d hn).plain) =
      cube n N d hn p := by cases p <;> rfl
  dsimp only
  rw [ht,Series.fetch,cube]
  dsimp only
  have ha' : a < Nat.clog 2 (N+2)+1 := Nat.lt_succ_of_le ha
  rw [tabGet _ #[] ha',tabGet _ #[] (Nat.lt_succ_of_le hi),
    tabGet _ #[] (Nat.lt_succ_of_le hj)]
  exact (columnFits hn ha hi hj hk hd p (Fin.cast hn s)).1

-- The constants use only the order of the fixed interpolation grid.
-- The result concerns the integer row tables in NodeEval, not RAM transitions.
theorem report (hN : 2^32 ≤ N) :
    let n := Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1
    limit n N ≤ coefficient n * precision N ∧
    measured Measured.count n N ≤ totalFactor n 1 0 * N ∧
    measured Measured.bits n N ≤ totalFactor n (coefficient n+3) 1 * N ∧
    ∀ a ≤ precision N, ∀ i ≤ 514*Short.radius N, ∀ j ≤ 514*Short.radius N,
    ∀ k ≤ N.sqrt, ∀ d, d = 1 ∨ d = 2 → ∀ p : Bool, ∀ s : Fin n,
      let T := build N d
      let V := Series.fetch (if p then T.weighted else T.plain) ⟨a,i,j,k⟩
      let z := (sampleM n N a i j d k s.val).value
      z = sample n N a i j d k s.val ∧
      EntryFits n N (coord n N a i j k s.val) ∧ fracFits (91*scale n N) z ∧
      EncodeFits (98*scale n N) n N k p z ∧ Words.rowSigned N ≤ 12*scale n N ∧
      fits (Words.rowSigned N) (V (Fin.cast Catalogue.orderEq s)) := by
  have h := measuredBound Catalogue.orderEq hN
  refine ⟨linear _ _,h.1,h.2,?_⟩
  intro a ha i hi j hj k hk d hd p s
  have hu := uniform Catalogue.orderEq ha hi hj hk hd p s
  simp only [sampleMEq]
  exact ⟨trivial,hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2.2,
    stored Catalogue.orderEq ha hi hj hk hd p s⟩

