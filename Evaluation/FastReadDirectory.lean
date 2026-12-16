import FastReadSeeds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Directory
open Calc RegularCount
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points

/-- Only N determines the stored image. Neither endpoint nor the query
    direction enters the precomputed part of the layout. -/
noncomputable def common : Codec ℕ := (Codec.headerFields.both Codec.commonFields).both
  ((Codec.points.via Radial.points).both (Codec.rowTables.via queryRows))

noncomputable def byMode (w p : Bool) :=
  (Codec.varying w p).both (Codec.tree.via (queryTree w p))

noncomputable def layout : Codec ℕ :=
  common.both (Codec.modes (fun w ↦ Codec.modes (byMode w)))

noncomputable def words (N : ℕ) := layout.pack N

def Bounded (D N : ℕ) := ∀ z ∈ words N, Width.Small (D*precision N) z

def Stored (m N : ℕ) (M : Mem w) :=
  ∀ (i : ℕ) (z : ℤ), (words N)[i]? = some z →
    divisionSpace N+i < m ∧ M (divisionSpace N+i) = (z:Word w)

theorem Stored.keep {T : Mem w} (h : Stored m N M) (e : ∀ i ≥ N, T i = M i) :
    Stored m N T := by
  intro i z hz
  rw [e _ (by unfold divisionSpace; omega)]
  exact h i z hz

structure Args (D : ℕ) where
  N : ℕ
  s : ℕ
  l : ℕ
  r : ℕ
  large : 2^32 ≤ N
  sample : s < grid N
  positive : 1 ≤ l
  start : l ≤ N.sqrt+1
  stop : r ≤ N.sqrt
  bounded : Bounded D N

variable {D : ℕ}

structure Input (x : Args D) (m : ℕ) (M : Mem w) : Prop where
  room : 13 ≤ m
  size : M 9 = (x.N:Word w)
  sample : M 10 = (x.s:Word w)
  start : M 11 = (x.l:Word w)
  stop : M 12 = (x.r:Word w)
  data : Stored m x.N M

def context (D : ℕ) : World (Args D) where
  N := Args.N
  loaded := Input
  keep := by
    intro w m k M T x hk h e
    refine ⟨h.room,?_,?_,?_,?_,h.data.keep ?_⟩
    · exact (e 9 le_rfl (Or.inl (by omega))).trans h.size
    · exact (e 10 (by decide) (Or.inl (by omega))).trans h.sample
    · exact (e 11 (by decide) (Or.inl (by omega))).trans h.start
    · exact (e 12 (by decide) (Or.inl (by omega))).trans h.stop
    · have := x.large
      exact fun i hi ↦ e i (by omega) (Or.inr hi)

theorem limits (x : Args D) :
    x.N ≤ 2^(2*precision x.N) ∧ x.s ≤ 2^(2*precision x.N) ∧
    x.l ≤ 2^(2*precision x.N) ∧ x.r ≤ 2^(2*precision x.N) := by
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (x.N+2)
  change x.N+2 ≤ 2^precision x.N at ht
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision x.N ≤ 2*precision x.N)
  have := Nat.sqrt_le_self x.N
  have := x.start
  have := x.stop
  exact ⟨by omega,x.sample.le.trans (gridFits (largeGrid x.large).prec),by omega,by omega⟩

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
