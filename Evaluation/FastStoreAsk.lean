import FastStoreCall

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace Directory
open Calc
variable {w a c m D : ℕ} {u : Fragment}

theorem exactAsk (ha : Answers D u L C) (hn : 2^32 ≤ N) (hx : L ≤ N) (hd : Bounded D N)
    (hc : C ≤ c) (g : Size N w a c) (M : Mem w) (ht : Valid m N M)
    (hl : (u.code a c).len < 2^w) :
    Exact (u.code a c).program (Pack.budget a (u.cost a c+1)) N w m := by
  have hm := ht.room
  have hw := ht.tables.room.fits
  refine ⟨Code.fits hm.le (hm.trans_le hw) hw hl,?_⟩
  intro st hv s l r hs hi hj hk
  let x : Args D := ⟨N,s,l,r,hn,hs,hi,hj,hk,hd⟩
  exact exactRun ha x hx st hc g hv

theorem fixedAsk :
    ∃ L B, ∀ a ≥ B, ∃ (ask : Program) (C : ℕ), 0 < C ∧
      ∀ N, 2^32 ≤ N → L ≤ N →
        ∀ m (M : Mem (a*precision N)), Valid m N M → Exact ask C N (a*precision N) m := by
  obtain ⟨D,hd⟩ := bounded
  obtain ⟨u,L,C,h⟩ := answers D
  obtain ⟨B,hb⟩ := (u.cubic (C+1)).room
  refine ⟨L,max B (divideWidth (C+1))+1,?_⟩
  intro a ha
  refine ⟨(u.code a (C+1)).program,Pack.budget a (u.cost a (C+1)+1),
    by unfold Pack.budget; omega,?_⟩
  intro N hn hx m M ht
  have hz : Size N (a*precision N) a (C+1) := ⟨hn,by omega,by omega,rfl⟩
  exact exactAsk h hn hx (hd N hn) (by omega) hz M ht
    ((u.length a _ (by omega)).trans_lt (hb a (by omega) N hn))

end Directory
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
