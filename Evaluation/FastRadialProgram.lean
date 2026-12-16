import FastRadialCore
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

open Seeds (steps common)
attribute [local irreducible] K D den common piBlock radiusCore
theorem radiusLength : radiusProgram.length = piBlock.len+4+radiusCore.len+1 := by
  simp only [radiusProgram,List.length_append,emitLen,show fetchArgs.length=4 by rfl,
    List.length_cons,List.length_nil]
  omega

theorem radiusFits (hn : N < 2^w) (hw : 10 ≤ w) :
    Fits radiusProgram N w N := by
  refine ⟨le_rfl,hn,hn.le,?_,?_⟩
  · have hh : radiusProgram.length ≤ 2^10 := by
      rw [radiusLength]
      unfold piBlock radiusCore
      decide
    exact hh.trans (Nat.pow_le_pow_right (by decide) hw)
  · intro r l h
    rw [radiusProgram,List.mem_append,List.mem_append,List.mem_append] at h
    rw [radiusLength]
    rcases h with h|h|h|h
    · have := legal _ _ h; omega
    · simp [fetchArgs] at h
    · have := legal _ _ h; omega
    · simp at h

theorem radiusExecute (s : Bank w) (mem : ℕ → Word w) (h0 : mem 0 = (H:Word w))
    (h1 : mem 1 = (n:Word w)) (h2 : mem 2 = (i:Word w)) (hm : 3 ≤ m)
    (hi : i < n) (hn : 0 < n) (hs : n ≤ 2^R) (hh : H ≤ R) (hw : 22*R+1800 ≤ w) :
    ∃ (t : State w) (k b : ℕ), Runs radiusProgram m (⟨0,s,mem⟩ : State w) t k b ∧
      k ≤ ticks w H+2 ∧ t.mem = mem ∧ Holds t.reg (Radial.value H i n) := by
  have hK : 7*K H+4 < w := by rw [K,steps]; omega
  obtain ⟨u,⟨x,hx,hp⟩,hu⟩ := piSpec s hK
  have ha : At radiusProgram 0 (piBlock.emit 0 ++ (fetchArgs ++ (radiusCore.emit (piBlock.len+4) ++ [.halt]))) := by
    intro j ins hj; rw [zero_add]; exact hj
  have hb := ha.right
  rw [zero_add,emitLen] at hb
  obtain ⟨v,hv,v0,v1,v5⟩ := fetchSpec mem u (by omega) hm hb.left
  obtain ⟨t,⟨y,hy,ht⟩,hv'⟩ := radiusSpec v (v0.trans h2) (v1.trans h1) (v5.trans hu) hi hn hs hh hw
  rw [← h0] at hp ht
  have hpi := hp.compile (by omega : 0 < m) ha.left
  rw [zero_add] at hpi
  have hc := hb.right
  rw [show fetchArgs.length=4 by rfl] at hc
  have hcore := ht.compile (by omega : 0 < m) hc.left
  have hstop := hc.right.head
  rw [emitLen] at hstop
  obtain ⟨c,hr⟩ := ((hpi.join hv).join hcore).finish hstop
  exact ⟨_,_,c,hr,by unfold ticks; omega,rfl,hv'⟩
