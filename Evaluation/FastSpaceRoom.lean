import FastSpaceEngine

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k B C D K L R : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Service
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit

variable {u v : Fragment}

/- Every fragment and all thresholds are chosen before N is supplied. -/
variable (h : Engine u v K L C D) (p : SizeOK u v K L a c)

structure Room (u v : Fragment) (K L a c N : ℕ) : Prop where
  size : Size N (a*precision N) a c
  low : 20 ≤ K*N
  limit : Relocate.limit N ≤ K*N
  n : N < 2^(a*precision N)
  threshold : L < 2^(a*precision N)
  fit : K*N ≤ 2^(a*precision N)
  grid : grid N ≤ 2^(a*precision N)
  setup : Fits (setup L u a c).program N (a*precision N) (K*N)
  ask : Fits (ask L v a c).program N (a*precision N) (K*N)

theorem Engine.available (h : Engine u v K L C D) (p : SizeOK u v K L a c)
    (hc : 0 < c) (hn : 2^32 ≤ N) : Room u v K L a c N := by
  obtain ⟨hl,hi⟩ := capacity h.room hn
  have hw : K*N ≤ 2^(a*precision N) := fits p.width
  have hd : 2 ≤ a := (Nat.le_add_left _ _).trans p.width
  have he : N < 2^(a*precision N) := by
    have hu : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    exact (by omega : N < 2^precision N).trans_le
      (Nat.pow_le_pow_right (by decide) (tableRoom hn hd rfl).1.le)
  obtain ⟨hp,hq⟩ := p.programs N hn
  have ht := hq
  rw [ask,Choose.pickLen] at ht
  exact ⟨⟨hn,hc,p.arithmetic,rfl⟩,hl,h.room _ hn,he,by omega,hw,gridRoom hd,
    Code.fits hi he hw hp,Code.fits hi he hw hq⟩

def firstCost (L : ℕ) (u : Fragment) (a c : ℕ) := L+8+(114+u.cost a c)
def askCost (L : ℕ) (v : Fragment) (a c : ℕ) := L+8+v.cost a c+1

noncomputable def total (K L : ℕ) (u v : Fragment) (a c : ℕ) :=
  K+9 + firstCost L u a c + askCost L v a c + ShortRange.worst L

theorem limits :
    K+9 ≤ total K L u v a c ∧ firstCost L u a c ≤ total K L u v a c ∧
    askCost L v a c ≤ total K L u v a c ∧ ShortRange.worst L ≤ total K L u v a c ∧
    L+67 ≤ total K L u v a c := by
  unfold total firstCost
  omega

theorem charge (h : k+1 ≤ (114+u.cost a c)*(N+1)*precision N) :
    L+8+k+1 ≤ firstCost L u a c*(N+1)*precision N := by
  rw [firstCost,Nat.add_mul,Nat.add_mul]
  have t : L+8 ≤ (L+8)*(N+1)*precision N := (Nat.le_mul_of_pos_right (L+8) (Nat.succ_pos N)).trans
    (Nat.le_mul_of_pos_right _ (precisionPos N))
  omega
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
