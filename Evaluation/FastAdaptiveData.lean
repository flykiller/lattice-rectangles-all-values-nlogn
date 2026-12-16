import FastLogWidth

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Tensor (Cap)
open InterpWidth (capArray capTab)
open Online (planSize)
set_option maxHeartbeats 600000
variable {n N M : ℕ}

theorem indexedMaximum {v : Index} (h : indexFits M v) :
    Online.square planSize v ≤ 2^M := by
  unfold Online.square
  apply capArray #[]
  intro i _
  apply capArray (.flat .empty)
  intro j _
  have hp := h i j
  generalize (v.getD i #[]).getD j (.flat .empty) = x at hp ⊢
  cases x with
  | flat => exact Nat.zero_le _
  | box c _ _ =>
    have hc : ValidBox M c := hp
    rw [planSize, transposeSize]
    exact max_le hc.size hc.size

theorem chartMaximum (hn : 2^32 ≤ N) (T : Box.Store) :
    Online.maxChart (Level.precompute N T) ≤ 2^(151*precision N) := by
  obtain ⟨a,b,c⟩ := indicesBuilt hn le_rfl T
  exact max_le (indexedMaximum a) (max_le (indexedMaximum b) (indexedMaximum c))

theorem momentMaximum (n N : ℕ) :
    Online.square id (makePowers N n) ≤ 2^((n+2)*precision N) := by
  unfold Online.square makePowers
  apply capTab #[]
  intro i
  apply capArray 0
  intro j _
  have hl := sqrtFits (N := N) le_rfl
  have t := scanBound hl (show i.val ≤ n from Nat.le_of_lt_succ i.isLt)
    (Nat.le_refl (N.sqrt+1)) j
  have h : N.sqrt + 1 ≤ 2^(2*precision N) := by
    rw [two_mul, pow_add]
    have h2 : 2 ≤ 2^precision N := Nat.le_self_pow (precisionPos N).ne' _
    have := Nat.mul_le_mul_left (2^precision N) h2
    omega
  refine t.trans ((Nat.mul_le_mul_right _ h).trans_eq ?_)
  rw [← pow_mul, ← pow_add, Nat.add_mul]
  ring_nf

theorem sampleMass (hn : 0 < n) (w : Bool) :
    LogWidth (fun N ↦ Interp.mass n (nodeSamples n N w)) := by
  let k := 14+2*n+Nat.clog 2 n
  refine ⟨Nat.clog 2 n+k+1, fun N _ ↦ ?_⟩
  have hp := precisionPos N
  have hc : Cap n (Nat.clog 2 n * precision N) :=
    (show Cap n (Nat.clog 2 n) from Nat.le_pow_clog (by decide) n).enlarge
      (Nat.le_mul_of_pos_right _ hp)
  change Interp.mass n (nodeSamples n N w) ≤ 2^((Nat.clog 2 n+k+1)*precision N)
  rw [Interp.mass, Fin.sum_ofFn]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 2^(k*precision N+1))
    (fun i _ ↦ (sampleLinear hn N i.val w).mag)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (hc.times (show Cap (2^(k*precision N+1)) (k*precision N+1) from le_rfl)).enlarge
    (by rw [Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul (Nat.clog 2 n) k]; omega)

namespace LogWidth

theorem root : LogWidth Nat.sqrt :=
  ⟨1, fun N _ ↦ by rw [Nat.one_mul]; exact sqrtFits le_rfl⟩

theorem gridSize : LogWidth grid :=
  ⟨2, fun _ hn ↦ gridFits (largeGrid hn).prec⟩

theorem denominatorSize : LogWidth Level.denominator := gridSize

theorem modulusSize : LogWidth (fun N ↦ (Short.modulus N).natAbs) := by
  refine ⟨2, fun N hn ↦ ?_⟩
  have he : (Short.modulus N).natAbs = grid N := by
    unfold Short.modulus
    rw [Int.natAbs_pow]
    rfl
  change Cap (Short.modulus N).natAbs (2*precision N)
  rw [he]
  exact gridFits (largeGrid hn).prec

theorem tags : LogWidth (fun N ↦ Online.tagCap N + Online.tagCap N) := by
  refine ⟨12, fun N hn ↦ ?_⟩
  have h := largeGrid hn
  have hr := h.room
  exact (tagFits (by omega) h.prec).trans_eq (by rw [← Nat.mul_assoc])

theorem radius : LogWidth Short.radius :=
  ⟨1, fun N _ ↦ by rw [Nat.one_mul]; exact CyclicRow.Width.radiusCap N⟩

theorem snapScale : LogWidth (fun N ↦ 2^Box.bits N) := by
  refine ⟨10, fun N hn ↦ Nat.pow_le_pow_right (by decide) ?_⟩
  exact (CoordData.boxBits (largeGrid hn)).trans_eq (by rw [← Nat.mul_assoc])

end LogWidth
end Rectangles.Analysis.Digits.Fast.RegularCount
