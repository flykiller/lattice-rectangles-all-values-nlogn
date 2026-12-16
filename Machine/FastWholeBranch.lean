import FastWholeBundle

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Whole
open Service.Choose
variable {r t : Bank w} {b D E : ℕ} {u : Fragment} {v : Code}
namespace Unified
namespace Plan
variable (p : Plan)

theorem runSmall (hn : N < p.cutoff) : p.RunBlock N := by
  let w := p.words N
  let s := (init w N).reg
  let M := (init w N).mem
  have he : (staged s (wrap w 1) 0).val = N := p.initVal N
  obtain ⟨t,T,b,hb,ht,hc⟩ := p.room.small hn (staged s (wrap w 1)) M he
  have hr := Service.Choose.small (v:=Reap.machine p.core p.scale p.div)
    (p.initVal N) (p.room.threshold N) (p.wordPos N) hn hb
  refine ⟨staged t 0,T,p.cutoff+8+b,?_,?_,hc⟩
  · rw [memory,ite_eq_left hn]
    exact hr
  · rw [budget,ite_eq_left hn]
    omega

theorem runLarge (hn : p.cutoff ≤ N) : p.RunBlock N := by
  have he := not_lt.mpr hn
  obtain ⟨t,T,j,hj,ht,hc⟩ := p.big.run p.scale p.room.width N hn
  have hr := Service.Choose.large (u:=Short.code p.cutoff)
    (p.initVal N) (p.room.threshold N) (p.wordPos N) hn rfl rfl hj
  refine ⟨t,T,p.cutoff+8+j,?_,?_,hc⟩
  · rw [memory,ite_eq_right he]
    exact hr
  · rw [budget,ite_eq_right he]
    omega

theorem run (N : ℕ) : p.RunBlock N := by
  rcases Nat.lt_or_ge N p.cutoff with h|h
  · exact p.runSmall h
  · exact p.runLarge h

theorem halted (N : ℕ) :
    ∃ (st : State (p.words N)) (j b : ℕ),
      Runs p.program (p.memory N) (init (p.words N) N) st j b ∧
      Rectangles.Paper.Exact N st ∧ j ≤ p.budget N ∧ b ≤ 6*p.words N*j := by
  obtain ⟨t,T,j,hj,ht,hc⟩ := p.run N
  obtain ⟨b,hb,hb'⟩ := hj.finish (p.positive N) (p.wordPos N)
  exact ⟨_,_,_,hb,hc,ht,hb'⟩

end Plan
end Unified
end Whole
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
