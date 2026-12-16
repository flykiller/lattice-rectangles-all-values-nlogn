import FastRegRoute
import FastRamProduct

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online
open TransferWidth (Fr)
open Series (Fraction)
open CyclicRow.Ram (PerformsProduct productRuns)
variable {L n N s a b D W : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}
  {z : VecZ} {r : Row} {q : Fraction × Fraction}

/-- Multiplication subroutines. Each call starts with its operands in registers
    0 and 1, leaves memory untouched and returns the signed product in register 2.
    Scheduling register loads and stores is a separate obligation. -/
def ProductRuns (N W k : ℕ) (ps : Pairs) :=
  (∀ op ∈ ps, PerformsProduct N W op.1 op.2) ∧ ps.length ≤ k ∧
  ps.length*(10*W+3) ≤ k*(10*W+3) ∧
  ps.length*(6*W*(10*W+3)) ≤ k*(6*W*(10*W+3))

theorem runPairs {k : ℕ} {ps : Pairs} (hN : 2^32 ≤ N) (hn : N < 2^W)
    (hw : L+1 < W) (h : Safe L ps) (hk : ps.length ≤ k) :
    ProductRuns N W k ps :=
  ⟨fun op ho => productRuns hN hn (h op ho).2.2 hw, hk, Nat.mul_le_mul_right _ hk,
   Nat.mul_le_mul_right _ hk⟩

theorem rowMachine (hN : 2^32 ≤ N) (hs : s < grid N) (hr : GoodRow N r)
    (hl : 16 ≤ L) (hp : precision N + 1 ≤ L)
    (g : Tables L n a b z v u) (w p : Bool) (d : ℕ) (hq : Fr D q.1 ∧ Fr D q.2)
    (hw : rowWidth n L D + 1 < W) :
    let T := bank n N a b z v u
    let m := takePowers (makePowers N n) d n
    let y := rowReplay n N s w p T r m.data q
    y.1 = Regular.row n N s w p T (.row r m.data q) ∧ Fr (rowWidth n L D) y.1 ∧
    m.reads = 2*(n+1) ∧ ProductRuns N W (rowProducts n) y.2 := by
  intro T m y
  have hh := eligible (by omega : 0 < N) hs hr hl hp
  have hL : L ≤ rowWidth n L D := by
    have := (lower n L).1
    unfold rowWidth seriesWidth Expr.width
    omega
  have ht : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hn : N < 2^W := (show N < 2^precision N by omega).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨he,hf,hk,hb⟩ := rowCost hh g w p d hq
  exact ⟨he, hf, momentReads .., runPairs hN hn hw hb hk⟩

/-- An explicit uniform word multiplier when the two input widths are B*P and C*P. -/
def multiplier (n B C : ℕ) :=
  C + ((n+16)*(B+4)+n+2)*(outer n+1)+4

theorem wordRoom (n B C P : ℕ) (hp : 0 < P) :
    rowWidth n (B*P) (C*P) + 1 < multiplier n B C * P := by
  let A := (n+16)*(B+4)+n+2
  have hi : inputWidth n (B*P) ≤ (n+16)*(B+4)*P := by
    unfold inputWidth
    rw [Nat.mul_assoc, Nat.add_mul B]
    exact Nat.mul_le_mul_left _ (by omega)
  have hn := Nat.le_mul_of_pos_right n hp
  have hx : max (inputWidth n (B*P)) n + 2 ≤ A*P := by
    unfold A
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have ht := Nat.mul_le_mul_right (outer n) hx
  change _ < (C + A*(outer n+1)+4)*P
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm A, Nat.mul_succ]
  unfold rowWidth seriesWidth Expr.width
  omega

theorem rowProducts128 : rowProducts 128 = 5299425 := by
  have h : outer 128 = 757056 := by have := cost128; omega
  rw [rowProducts,h]

#print axioms rowMachine
#print axioms wordRoom
#print axioms rowProducts128
end Rectangles.Analysis.Digits.Fast.RegularCount
