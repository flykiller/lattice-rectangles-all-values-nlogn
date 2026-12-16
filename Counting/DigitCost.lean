import DigitProgram

noncomputable section
namespace Rectangles.Analysis.Digits
open Line Spread Spread.TwoPass
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N : ℕ}

-- The arrays used here are those produced by the executable program.
-- These counters begin once the packet lists and the samples are ready.
def downstreamWork (N : ℕ) :=
  WindowDigits.jobs N (groupBits N) + (column N false).ticks + (column N true).ticks +
    (fastGroups N (weightData N)).ticks + Front.jobs N (parameters N)

def downstreamCells (N : ℕ) :=
  16*N.sqrt + 6*(Spread.sources N).card + 6*Safe.wideWidth N + MainFFT.len N +
    5*N.sqrt + 4*N + Front.cells N (parameters N)

theorem downstream (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    downstreamWork N ≤ 7462*N*(precision N+1) ∧
    downstreamCells N ≤ 284*N+130 ∧
    ZTransform.contract N (Front.assemble N (Final.capacity N) (parameters N)) := by
  have h := parametersValid hn
  refine ⟨(correct N).1,(correct N).2,?_,?_,Front.downstream hn h⟩
  · unfold downstreamWork
    nlinarith only [WindowDigits.jobsBound hn (weightBits N),columnWork hn false,columnWork hn true,
      (groupResult hn).2.1,(fastSpec N (weightData N)).2,Front.jobBound hn h,Nat.zero_le (N*precision N)]
  · have hl : MainFFT.len N ≤ 16*N := (Front.sizes hn).2.1
    have hc := Front.cellBound hn h
    have hs := sourcesBound N
    have hw := (widthBounds hn).2
    have hp := Seeds.precisionSmall hn
    have hk := Nat.sqrt_le_self N
    unfold downstreamCells Safe.wideWidth
    omega

open Finset

-- Each call of col enumerates all directions. Each packet computes both
-- components of the packed coefficient, for both orders in computeInput.
def directVisits (N : ℕ) :=
  4*(Digits.sources N).length*(pairs (2*N.sqrt-1)).length

theorem atLeastRoots (N : ℕ) : N.sqrt ≤ (Digits.sources N).length := by
  classical
  rw [← List.toFinset_card_of_nodup (sourcesNodup N),sourcesEq]
  let f : ℕ → Source := fun k => ⟨k+1,1⟩
  rw [← Finset.card_range N.sqrt]
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by simp [f],by simp [f];omega⟩,
      Poles.memUnits (Nat.succ_pos k) _⟩
  · intro i _ j _ h
    exact Nat.succ.inj (congrArg Sigma.fst h)

theorem atLeastPairs (K : ℕ) : K*(K-1) ≤ (pairs (2*K-1)).length := by
    have h : (Ico K (2*K) ×ˢ Ico 1 K) ⊆ (pairs (2*K-1)).toFinset := by
      intro p hp
      simp only [mem_product,mem_Ico] at hp
      rw [List.mem_toFinset,memPairs]
      omega
    rw [← List.toFinset_card_of_nodup (uniquePairs _)]
    have hc := card_le_card h
    rw [card_product,Nat.card_Ico,Nat.card_Ico,show 2*K-K = K by omega] at hc
    exact hc

theorem directLower (N : ℕ) :
    4*N.sqrt*N.sqrt*(N.sqrt-1) ≤ directVisits N := by
  rw [directVisits]
  exact (show 4*N.sqrt*N.sqrt*(N.sqrt-1) = 4*N.sqrt*(N.sqrt*(N.sqrt-1)) by ring).le.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (atLeastRoots N)) (atLeastPairs N.sqrt))

theorem directExceeds (C L : ℕ) :
    ∃ n ≥ L, C*n*(precision n+1) < directVisits n := by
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
  have hx : C*(precision n+1) < 4*(k-1) := by
    have hc : C ≤ m := by unfold m; omega
    have hh := Nat.mul_le_mul hc (Nat.add_le_add_right he 1)
    nlinarith [Nat.sub_add_cancel hk]
  refine ⟨n,hk'.trans (Nat.le_mul_of_pos_right _ hk),lt_of_lt_of_le ?_ (directLower n)⟩
  rw [show n.sqrt = k from Nat.sqrt_eq k]
  have hw := Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < n)
  unfold n at hw ⊢
  nlinarith only [hw]

end Rectangles.Analysis.Digits
