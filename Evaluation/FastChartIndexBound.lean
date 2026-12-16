import FastChartBound
import FastChartSlots

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Strip Transfer Level
open Online (chartSize)
variable {L N s m d l r : ℕ} {C : ChartZ}

theorem transposeSize (C : ChartZ) : chartSize (transposeZ C) = chartSize C := by
  simp only [chartSize,transposeZ]
  omega

structure ValidBox (L : ℕ) (C : ChartZ) : Prop where
  size : chartSize C ≤ 2^L
  first : 0 < C.s.A
  second : 0 < C.s.B
  det : C.s.a*C.k - C.j*C.s.b = 1 ∨ C.s.a*C.k - C.j*C.s.b = -1

theorem ValidBox.nonzero (h : ValidBox L C) : C.s.a*C.k - C.j*C.s.b ≠ 0 := by
  rcases h.det with he|he <;> omega

theorem ValidBox.orient (h : ValidBox L C) (N : ℕ) (x : ℤ) (m : ℕ) :
    ValidBox L (Box.orient N x m C) := by
  unfold Box.orient
  split
  · refine ⟨(transposeSize C).trans_le h.size,h.second,h.first,?_⟩
    simp only [transposeZ]
    rw [mul_comm C.s.b C.j,mul_comm C.k C.s.a]
    rcases h.det with he|he <;> omega
  · exact h

theorem largeGrid (hn : 2^32 ≤ N) : CoordData (2*precision N) N 0 := by
  have hp : 32 < precision N := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    omega
  exact ⟨by omega,by omega,by unfold grid; positivity,by omega⟩

theorem repBound {j : ℕ} (hj : j < 16*N.sqrt*m) : rep N m j ≤ grid N := by
  let v := 16*N.sqrt*m
  have hp : 0 < v := Nat.zero_lt_of_lt hj
  change (j*grid N+v-1)/v ≤ grid N
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  have h : j*grid N ≤ grid N*v := by
    rw [Nat.mul_comm (grid N)]
    exact Nat.mul_le_mul_right _ hj.le
  omega

theorem CoordData.localBound (g : CoordData L N 0) (hd : d ≤ N.sqrt) :
    0 < localSize N d ∧ localSize N d ≤ 2^L := by
  have hp : Nat.clog 2 (N+2)+1 ≤ L := g.prec
  have hL := g.room
  unfold localSize
  refine ⟨lt_of_lt_of_le ?_ (le_max_left _ _),max_le ?_ (hd.trans g.root)⟩
  · unfold Short.radius; positivity
  · rw [Short.radius,show 512 = 2^9 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

-- These arguments are precisely the entry used by Level.index, including
-- the last representative, which can equal the right endpoint of the grid.
def entryChart (N d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (slots N d)) : ChartZ :=
  let e := (i.val+1)*d
  chart N (rep N (localSize N d) j.val) (localSize N d) (e/D*D) e

theorem entrySize (hn : 2^32 ≤ N) (d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (slots N d)) :
    chartSize (entryChart N d D i j) ≤ 2^(151*precision N) := by
  have hd : 0 < d := by
    by_contra! h
    have hi := Nat.zero_lt_of_lt i.isLt
    rw [show d = 0 by omega, Nat.div_zero] at hi
    omega
  have he := (Nat.le_div_iff_mul_le hd).mp i.isLt
  have hh : d ≤ N.sqrt := (Nat.le_mul_of_pos_left d (Nat.succ_pos i.val)).trans he
  have g := largeGrid hn
  obtain ⟨hm,hk⟩ := g.localBound hh
  have hs : rep N (localSize N d) j.val ≤ grid N := repBound j.isLt
  have hl := (Nat.div_mul_le_self ((i.val+1)*d) D).trans he
  have hL := g.room
  exact (g.chartBound hs hm hk hl ((i.val+1)*d)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem entryBox (hn : 2^32 ≤ N) (d D : ℕ) (i : Fin (N.sqrt/d)) (j : Fin (slots N d))
    (hf : Strip.flat (entryChart N d D i j) ≠ true) (x : ℤ) (b : ℕ) :
    ValidBox (151*precision N) (Box.orient N x b (entryChart N d D i j)) := by
  have hh : ¬ ((entryChart N d D i j).s.A = 0 ∨ (entryChart N d D i j).s.B = 0) :=
    fun h => hf (decide_eq_true h)
  apply ValidBox.orient
  refine ⟨entrySize hn d D i j,Nat.pos_of_ne_zero (fun h => hh (.inl h)),
    Nat.pos_of_ne_zero (fun h => hh (.inr h)),Or.inl ?_⟩
  exact chartCross ..

theorem ValidBox.small {n q : ℕ} {z : VecZ} {V : Array AxisData} (h : ValidBox L C)
    (hz : Bounded L z)
    (hp : ∀ l : Fin 3, ∀ e : Fin 2, ∀ i < q, ∀ j ≤ i, Bounded L (poleAt V l.val e.val i j))
    (hr : ∀ l : Fin 3, ∀ i < n, ∀ j ≤ i, ∀ r ≤ j, Bounded L (regularAt V l.val i j r))
    (t : Tips) : smallInput L n q (some ⟨z,.box C V t⟩) :=
  ⟨hz,h.size,h.first,h.nonzero,hp,hr⟩

#print axioms entrySize
#print axioms entryBox
#print axioms ValidBox.small
end Rectangles.Analysis.Digits.Fast.RegularCount
