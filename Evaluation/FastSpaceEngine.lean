import FastSpaceShortBound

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
structure Engine (u v : Fragment) (K L C D : ℕ) : Prop where
  room : Adequate K
  bound : ∀ N, 2^32 ≤ N → Directory.Bounded D N
  first : ∀ {N m a c w : ℕ}, L ≤ N → C ≤ c → Size N w a c → Relocate.limit N ≤ m →
    Fills N m w (u.cost a c) (u.code a c) (Directory.Valid m N)
  query : Directory.Answers D v L C

theorem engine : ∃ (u v : Fragment) (K L C D : ℕ), Engine u v K L C D := by
  obtain ⟨K,hk⟩ := peak
  obtain ⟨D,hd⟩ := Directory.bounded
  obtain ⟨u,L,C,f⟩ := Full.continuation
  obtain ⟨v,R,B,g⟩ := Directory.answers D
  refine ⟨u,v,K,max L R,max C B,D,hk,hd,?_,?_⟩
  · intro N m a c w hl hc z hm
    exact f ((le_max_left _ _).trans hl) ((le_max_left _ _).trans hc) z hm
  · intro x hl w a c m st hc z h
    exact g x ((le_max_right _ _).trans hl) st ((le_max_right _ _).trans hc) z h

def setup (L : ℕ) (u : Fragment) (a c : ℕ) :=
  Choose.pick L ShortRange.prepare (boot ⋆ₘ u.code a c)

def ask (L : ℕ) (v : Fragment) (a c : ℕ) :=
  Choose.pick L ShortRange.query (v.code a c)

theorem setupLength (ha : 1 ≤ a) :
    (setup L u a c).len ≤ L+10+58+boot.len+u.cost a c := by
  rw [setup,Choose.pickLen,ShortRange.prepareLen,Code.len,← Nat.add_assoc]
  exact Nat.add_le_add_left (u.length a c ha) _

theorem askLength (ha : 1 ≤ a) : (ask L v a c).len ≤ L+10+1+v.cost a c := by
  rw [ask,Choose.pickLen]
  exact Nat.add_le_add_left (v.length a c ha) _

structure SizeOK (u v : Fragment) (K L a c : ℕ) : Prop where
  width : K+2 ≤ a
  arithmetic : divideWidth c ≤ a
  programs : ∀ N, 2^32 ≤ N →
    (setup L u a c).len < 2^(a*precision N) ∧ (ask L v a c).len < 2^(a*precision N)

theorem chooseWidth (u v : Fragment) (K L c : ℕ) : ∃ B, ∀ a ≥ B, SizeOK u v K L a c := by
  obtain ⟨F,h⟩ := ((Cubic.const (L+10+58+boot.len)).add (u.cubic c)).room
  obtain ⟨G,g⟩ := ((Cubic.const (L+10+1)).add (v.cubic c)).room
  refine ⟨max (max F G) (max (K+2) (divideWidth c)),?_⟩
  intro a ha
  refine ⟨by omega,by omega,fun N hn ↦ ?_⟩
  exact ⟨(setupLength (by omega)).trans_lt (h a (by omega) N hn),
    (askLength (by omega)).trans_lt (g a (by omega) N hn)⟩
end Cells.Service

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
