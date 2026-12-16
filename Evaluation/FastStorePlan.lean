import FastStoreChart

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

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Level
variable {c : ChartZ} {m s l r : ℕ}

def planCost (B : ℕ) := 100*(1+B+B*B)

theorem planParts {v : Level.Plan} {u : Bool} {t : Tips} {a b : Level.Header}
    (h : Codec.unfoldPlan v = (u,t,c,a,b))
    (ht : Enclosed (tipsCost (B+B*B)) (Codec.tips.pack t))
    (hc : Enclosed (5*B+12) (Codec.chart.pack c))
    (ha : Enclosed (5*B+12) (Codec.header.pack a))
    (hb : Enclosed (5*B+12) (Codec.header.pack b)) :
    Enclosed (planCost B) (Codec.plan.pack v) := by
  let d := Codec.flag.pair (Codec.tips.pair (Codec.chart.pair (Codec.header.pair Codec.header)))
  change Enclosed _ (d.pack (Codec.unfoldPlan v))
  rw [h]
  exact ((flagWord u).joined (ht.joined (hc.joined (ha.joined hb)))).up
    (by unfold tipsCost planCost; omega)

theorem planFit (hn : 2^32 ≤ N)
    (h : Online.chartSize (Strip.chart N s m l r) ≤ 2^(151*precision N)) :
    Enclosed (planCost (maxField N)) (Codec.plan.pack
      (Level.prepare N (Direction.store N Direction.table) s m l r)) := by
  have he : 2^(151*precision N) ≤ maxField N :=
    Nat.pow_le_pow_right (by decide) (by omega : 151*precision N ≤ 152*precision N)
  have he' : 1 ≤ maxField N := Nat.one_le_two_pow
  simp only [Level.prepare]
  split
  · have hh : Enclosed (5*maxField N+12) (Codec.header.pack noHeader) :=
      headerWords (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
    have hc : Online.chartSize noChart ≤ maxField N := he'
    exact planParts (u := false) rfl (tips N s m l r (h.trans he)) (chartWords hc) hh hh
  · have ht : Online.chartSize (transposeZ (Strip.chart N s m l r)) ≤ 2^(151*precision N) :=
      (transposeSize _).le.trans h
    exact planParts (u := true) rfl (tipWords .empty ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
      (chartWords (h.trans he)) (headerLimit hn h) (headerLimit hn ht)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
