import FastCellEnds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x l r : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Front
open Line Line.Fixed Level
attribute [local irreducible] Assignment.execute Assignment.program

def stage : Fragment where
  code a _ := indexCode a
  cost a _ := 12*ticks a+7670
  length a _ _ := (Assignment.bothLen a).le
  cubic _ := (Cubic.product.times 12).add (Cubic.const 7670)

def run := stage.seq Leaf.both

def result (N x l r : ℕ) (M T : Mem w) : Prop :=
  Leaf.written N x l r T ∧ (∀ V, readBoth N x T V = (Level.query N x V l r).data) ∧
  ∀ i ≥ 60 + Batch.depth Leaf.parts, T i = M i

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : IndexRequest N x l r M) (p : Leaf.Parameters N x M)
    (ha : 7 ≤ a) (hc : Leaf.divisionScale ≤ c)
    (hx : x < grid N) (hl : 1 ≤ l) (hu : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt) :
    run.Works a c m N s M (result N x l r M) := by
  obtain ⟨t,T,ht,hs,hm,hb,hf⟩ :=
    indexRun g.large ha g.width h.tables h.regs hx hl hu hr hi
  obtain ⟨v,V,j,hj,hk,hv,hz,he⟩ :=
    Leaf.pair g ⟨hs,hm⟩ (Leaf.parameters p hb hf) hc hx hu hr hb
  refine ⟨_,_,_,ht.seq hj,Nat.add_le_add (le_refl _) hk,hv,hz,hz.1.matches,?_⟩
  intro i hi
  rw [he i (by omega) (by omega),hf i (by omega)]

theorem service (hc : Leaf.divisionScale ≤ c) :
    ∃ B, ∀ a ≥ B, 7 ≤ a ∧ divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x l r (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → IndexRequest N x l r M → Leaf.Parameters N x M →
      x < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
      run.Finished a c m N s M (result N x l r M) := by
  have hp : 0 < c := lt_of_lt_of_le (by unfold Leaf.divisionScale; positivity) hc
  obtain ⟨B,hb⟩ := run.finish hp
  refine ⟨max 7 B,?_⟩
  intro a ha
  have ha' : 7 ≤ a := by omega
  obtain ⟨hd,hb'⟩ := hb a (by omega)
  refine ⟨ha',hd,?_⟩
  intro N hn m x l r s M h hi hq hx hl hu hr
  exact hb' N hn m s M _ h (machine ⟨hn,hp,hd,rfl⟩ h hi hq ha' hc hx hl hu hr)

end Cells.Front
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
