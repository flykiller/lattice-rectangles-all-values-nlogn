import FastCellAxes
import FastDirectionPages
import FastIndexCore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N x k : ℕ} 

namespace Cells.OrderRead
open Line Line.Fixed Level RegularCount Finset
open TransferWidth (Scalar)
variable {C : ChartZ} {A B : ℕ} {u : VecZ} {H : Level.Header}

theorem direction (N : ℕ) (z : Build.Shape) (hu : u ∈
    (Box.page (Direction.store N Direction.table) z).directions) :
    u ∈ directions (2^z.1) (2^z.2) := by
  unfold Box.page Direction.store Catalogue.bank Catalogue.bankFrom at hu
  by_cases hx : z.1 < dimCount N
  · rw [tabGet _ _ hx] at hu
    by_cases hy : z.2 < dimCount N
    · rw [tabGet _ _ hy] at hu
      dsimp only at hu
      split at hu
      · exact (Direction.memSlopes _ _ _).mp (by simpa [Direction.table] using hu)
      · simp at hu
    · rw [Direction.getFn _ _ hy] at hu
      simp at hu
  · rw [Direction.getFn _ _ hx] at hu
    simp at hu

theorem limits (ha : A ≤ 2^k) (hb : B ≤ 2^k) (hu : u ∈ directions A B) :
    u.1.natAbs ≤ 2^(k+1) ∧ u.2.natAbs ≤ 2^(k+1) := by
  simp only [directions,mem_product,mem_Icc] at hu
  have hp := Nat.one_le_two_pow (n:=k)
  rw [pow_succ]
  omega

theorem code (N : ℕ) (z : Build.Shape) (a b : ℤ)
    (hz : z.1 ≤ k) (hz' : z.2 ≤ k) (ha : A ≤ 2^k) :
    let T := (Box.page (Direction.store N Direction.table) z).directions
    let q := Box.code A a b T
    q.1.1.natAbs ≤ 2^(k+1) ∧ q.1.2.natAbs ≤ 2^(k+1) := by
  let T := (Box.page (Direction.store N Direction.table) z).directions
  have hp := Nat.one_le_two_pow (n:=k)
  have he : 2^(k+1) = 2^k*2 := pow_succ _ _
  have aux (i : ℕ) :
      let u := T.getD i (1,-(A:ℤ)-1)
      u.1.natAbs ≤ 2^(k+1) ∧ u.2.natAbs ≤ 2^(k+1) := by
    by_cases hi : i < T.size
    · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some]
      exact limits (Nat.pow_le_pow_right (by decide) hz) (Nat.pow_le_pow_right (by decide) hz')
        (direction N z (Array.getElem_mem hi))
    · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_gt hi),
        Option.getD_none]
      omega
  change (Box.code A a b T).1.1.natAbs ≤ _ ∧ (Box.code A a b T).1.2.natAbs ≤ _
  simp only [Box.code]
  split_ifs
  · simp only; omega
  · simp only; omega
  · exact aux _

noncomputable def pageHeader (N : ℕ) (C : ChartZ) :=
  Level.header N (Direction.store N Direction.table) C

def valid (N : ℕ) (H : Level.Header) :=
  Scalar (152*precision N) H.address.code.1.1 ∧ Scalar (152*precision N) H.address.code.1.2

theorem header (h : Axes.Bounds N x C) : valid N (pageHeader N C) := by
  have hg := h.coords.room
  have hb := h.valid.size
  unfold Online.chartSize at hb
  have ha : C.s.A ≤ 2^(151*precision N) := by omega
  have hd : C.s.B ≤ 2^(151*precision N) := by omega
  have hz : Nat.clog 2 C.s.A ≤ 151*precision N :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr ha
  have hz' : Nat.clog 2 C.s.B ≤ 151*precision N :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hd
  obtain ⟨hl,hr⟩ := code N (Nat.clog 2 C.s.A,Nat.clog 2 C.s.B) C.s.a C.s.b hz hz' ha
  have hu : 151*precision N + 1 ≤ 152*precision N := by omega
  exact ⟨(scalarFromAbs hl).up hu,(scalarFromAbs hr).up hu⟩

theorem pickEq (N x : ℕ) (C : ChartZ) :
    Axes.pick N x C (pageHeader N C) (pageHeader N (transposeZ C)) =
    pageHeader N (Axes.oriented N x C) := by
  rw [Axes.pick,Axes.orientEq]
  split <;> rfl

theorem selected (h : Axes.Bounds N x C) :
    valid N (Axes.pick N x C (pageHeader N C) (pageHeader N (transposeZ C))) := by
  rw [pickEq]
  exact header h.orient

end Cells.OrderRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
