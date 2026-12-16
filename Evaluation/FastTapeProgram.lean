import FastTapeAccess
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {u : Part} {s t : Bank w} {M L : Mem w}
theorem safe (u : Part) (a : ℕ) {r : Reg} {l : ℕ} (h : Instr.branch r l ∈ u.emit a) :
    l ≤ a+u.len := by
  induction u generalizing a with
  | cpu v => exact legal v a h
  | get j x | save j x =>
    simp [Part.emit] at h
    have := legal _ _ h
    rw [addrLen] at this
    rw [Part.len]; omega
  | seq v q ih ig =>
    rw [Part.emit,List.mem_append] at h
    rw [Part.len]
    rcases h with h | h
    · have := ih _ h; omega
    · have := ig _ h; omega

def closed (u : Part) := u.emit 0 ++ [.halt]

theorem closedFits (hN : N < 2^w) (h : u.len+1 ≤ 2^w) : Fits (closed u) N w N := by
  have he : (closed u).length = u.len+1 := by simp [closed,partLen]
  refine ⟨le_rfl,hN,hN.le,he.le.trans h,?_⟩
  intro r k hk
  simp [closed] at hk
  have := safe _ _ hk
  omega

theorem timeBound (u : Part) (hw : 0 < w) : u.time w ≤ u.time 1*w^2 := by
  induction u with
  | get | save =>
    simp only [Part.time]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | cpu => simp [Part.time,quota]
  | seq _ _ ih ig =>
    simp only [Part.time,add_mul]; exact Nat.add_le_add ih ig

theorem Run.close (h : Run u s M t L) (hm : u.room ≤ N) (hn : N < 2^w) (hw : 0 < w) :
    ∃ k c, Runs (closed u) N (⟨0,s,M⟩ : State w) ⟨u.len,t,L⟩ k c ∧
      k ≤ (u.time 1+1)*w^2 ∧ c ≤ 6*(u.time 1+1)*w^3 := by
  have ha : At (closed u) 0 (u.emit 0 ++ [.halt]) := by
    intro j ins hj; rw [zero_add]; exact hj
  obtain ⟨k,hk,hp⟩ := h.compile hm hn.le ha.left
  have he := ha.right.head
  rw [zero_add] at hp
  rw [zero_add,partLen] at he
  obtain ⟨c,hc⟩ := hp.finish he
  have ht : k+1 ≤ (u.time 1+1)*w^2 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (hk.trans (timeBound u hw)) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  exact ⟨_,_,hc,ht,((runBound hw hc).trans (Nat.mul_le_mul_left _ ht)).trans_eq (by ring)⟩

