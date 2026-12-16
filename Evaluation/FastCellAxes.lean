import FastCellStable
import FastReaderCore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N x : ℕ} 

namespace Cells.Axes
open Line Line.Fixed Level RegularCount
open TransferWidth (Scalar)
variable {C : ChartZ}

structure Bounds (N x : ℕ) (C : ChartZ) : Prop where
  size : 2^32 ≤ N
  sample : x < grid N
  valid : ValidBox (151*precision N) C

theorem entry (hn : 2^32 ≤ N) (hx : x < grid N)
    (d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (Level.slots N d))
    (hf : Strip.flat (entryChart N d D i j) ≠ true) :
    Bounds N x (entryChart N d D i j) := by
  have hh : ¬ ((entryChart N d D i j).s.A = 0 ∨ (entryChart N d D i j).s.B = 0) :=
    fun h ↦ hf (decide_eq_true h)
  exact ⟨hn,hx,entrySize hn d D i j,Nat.pos_of_ne_zero (fun h ↦ hh (.inl h)),
    Nat.pos_of_ne_zero (fun h ↦ hh (.inr h)),Or.inl (chartCross ..)⟩

theorem Bounds.coords (h : Bounds N x C) : CoordData (151*precision N) N x := by
  have g := largeGrid h.size
  have ht := g.room
  exact ⟨by omega,by omega,h.sample,g.pos⟩

def first (N x : ℕ) (C : ChartZ) := Box.axisA N x (denominator N) C
def second (N x : ℕ) (C : ChartZ) := Box.axisA N x (denominator N) (transposeZ C)
def origin (N x : ℕ) (C : ChartZ) := Box.axis N x (denominator N) C.o.1 C.o.2 1

def swap (N x : ℕ) (C : ChartZ) := Box.sq (first N x C) < Box.sq (second N x C)
instance (N x : ℕ) (C : ChartZ) : Decidable (swap N x C) := by unfold swap; infer_instance

def oriented (N x : ℕ) (C : ChartZ) := Box.orient N x (denominator N) C
def pick (N x : ℕ) (C : ChartZ) (h g : Level.Header) := if swap N x C then g else h

theorem orientEq (N x : ℕ) (C : ChartZ) :
    oriented N x C = if swap N x C then transposeZ C else C := rfl

theorem Bounds.orient (h : Bounds N x C) : Bounds N x (oriented N x C) :=
  ⟨h.size,h.sample,h.valid.orient N x (denominator N)⟩

theorem Bounds.nonzero (h : Bounds N x C) : first N x C ≠ 0 := by
  apply CoordData.axisNonzero N x h.valid.first
  by_contra! h'
  apply h.valid.nonzero
  rw [h'.1,h'.2,zero_mul,zero_mul,sub_zero]

theorem Bounds.axes (h : Bounds N x C) :
    Bounded (755*precision N) (origin N x C) ∧ Bounded (755*precision N) (first N x C) ∧
      Bounded (755*precision N) (second N x C) := by
  have g := h.coords
  have hh := h.valid.size
  unfold Online.chartSize at hh
  have ht (z : ℤ) (hz : z.natAbs ≤ 2^(151*precision N)) := scalarFromAbs hz
  have hu : 5*(151*precision N) ≤ 755*precision N := by omega
  exact ⟨(g.axis (ht C.o.1 (by omega)) (ht C.o.2 (by omega)) (d:=1) Nat.one_le_two_pow).up hu,
    (g.axis (ht C.s.a (by omega)) (ht C.j (by omega)) (d:=C.s.A) (by omega)).up hu,
    (g.axis (ht C.s.b (by omega)) (ht C.k (by omega)) (d:=C.s.B) (by omega)).up hu⟩

theorem gatherEq (N x : ℕ) (C : ChartZ) (h g : Level.Header) (T : Box.Store) :
    let a := oriented N x C
    let r := Level.openBox N T a (pick N x C h g) (Box.key N x (denominator N) a)
    Level.gather N T x (denominator N) (.box C h g) = ⟨.box a r.data,r.reads⟩ := rfl

end Cells.Axes
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
