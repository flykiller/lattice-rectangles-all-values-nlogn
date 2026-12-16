import SparseCost

noncomputable section
namespace Rectangles.Analysis.Digits.Sparse
open Line
set_option maxHeartbeats 800000

-- For every grid point, prunedCode builds chosenList for both components.
-- This counts only the initial range visited by the first filter.
def correctionVisits (N : ℕ) :=
  2*grid N*(List.range (2*N.sqrt)).length

theorem correctionLower (N : ℕ) :
    4*N*N.sqrt ≤ correctionVisits N := by
  have h : N ≤ grid N := by have := (Safe.gridAll N).2; omega
  rw [correctionVisits,List.length_range]
  calc
    _ = 2*N*(2*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)

theorem correctionExceeds (C L : ℕ) :
    ∃ n ≥ L, C*n*(precision n+1) < correctionVisits n := by
  let m := C+L+4
  let k := 2^m
  let n := k*k
  have hm : 4 ≤ m := by unfold m; omega
  have hp : m^2 ≤ k := by
    suffices ∀ r : ℕ, 4 ≤ r → r^2 ≤ 2^r from this m hm
    intro r hr
    induction r,hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      rw [pow_succ 2 r]
      nlinarith
  have hk : 1 ≤ k := by nlinarith
  have hk' : L ≤ k := by
    have : L ≤ m := by unfold m; omega
    nlinarith
  have hn : 2 ≤ n := by unfold n; nlinarith
  have he : precision n ≤ m+m+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ,pow_add]
    change n+2 ≤ n*2
    omega
  have hx : C*(precision n+1) < 4*k := by
    have hc : C ≤ m := by unfold m; omega
    have hh := Nat.mul_le_mul hc (Nat.add_le_add_right he 1)
    nlinarith [Nat.sub_add_cancel hk]
  refine ⟨n,hk'.trans (Nat.le_mul_of_pos_right _ hk),lt_of_lt_of_le ?_ (correctionLower n)⟩
  rw [show n.sqrt = k from Nat.sqrt_eq k]
  have hw := Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < n)
  unfold n at hw ⊢
  nlinarith only [hw]


end Rectangles.Analysis.Digits.Sparse
