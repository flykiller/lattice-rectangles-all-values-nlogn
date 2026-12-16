import FastCellFront
import FastCellTips
import FastCellPoint

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x i : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line

/- All fragments can share one word width and one division table. -/
namespace Fragment
variable {u : Fragment} {us : List Fragment} {P : Mem w → Prop}

def total (a c : ℕ) : List Fragment → ℕ
  | [] => 0
  | v :: vs => v.cost a c + total a c vs

theorem growth (us : List Fragment) (c : ℕ) : Cubic (fun a ↦ total a c us) := by
  induction us with
  | nil => exact Cubic.const 0
  | cons v vs ih => exact (v.cubic c).add ih

theorem part (h : u ∈ us) (a c : ℕ) : u.cost a c ≤ total a c us := by
  induction us with
  | nil => simp at h
  | cons v vs ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right _ _
    · exact (ih ht).trans (Nat.le_add_left _ _)

structure Room (us : List Fragment) (N w a c : ℕ) : Prop where
  size : Size N w a c
  lower : 7 ≤ a
  space : total a c us < 2^w

theorem common (us : List Fragment) (hc : 0 < c) :
    ∃ B, ∀ a ≥ B, ∀ N, 2^32 ≤ N → Room us N (a*precision N) a c := by
  obtain ⟨B,hb⟩ := (growth us c).room
  exact ⟨max 7 (max B (divideWidth c)),fun a ha N hn ↦
    ⟨⟨hn,hc,by omega,rfl⟩,by omega,hb a (by omega) N hn⟩⟩

theorem Room.finish (g : Room us N w a c) (hu : u ∈ us) (h : Ready m N s M)
    (ht : u.Works a c m N s M P) :
    u.Finished a c m N s M P := by
  have hw := g.size.positiveWidth
  have hn := h.space
  have hl := h.tables.room.fits
  have h7 := g.lower
  have he := ((u.length a c (by omega)).trans (part hu a c)).trans_lt g.space
  obtain ⟨t,T,b,hb,hb',hs,hp⟩ := ht
  obtain ⟨j,hj,hj'⟩ := hb.finish (by omega) hw
  exact ⟨Code.fits hn.le (hn.trans_le hl) hl he,_,_,_,hj,Nat.succ_le_succ hb',hj',hs,hp⟩

end Fragment

namespace SingleRead

def run := Batch.fragment addr 60 indices

def values (N x i : ℕ) := [(i:ℤ),((x*i%Level.denominator N:ℕ):ℤ),((i+1:ℕ):ℤ)]

theorem works (g : Size N w a c) (h : Ready m N s M)
    (hp : RequestRead.Parameters N x M) (hi : M 59 = (i:Word w)) (hx : x < grid N)
    (hr : i ≤ N.sqrt) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 60 (values N x i) ∧ Stable M T 60 (Batch.depth indices)) := by
  have hv : Inputs addr (inputs N x i) 60 M := by
    intro j
    cases j <;> simp only [addr,inputs,Int.cast_natCast,hp.sample,hp.grid,hi] <;> decide
  rw [values,← evaluated]
  exact Batch.works _ g h hv (valid N x i) (bounded g.large hx hr) (by decide) (by decide) hc

end SingleRead
end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
