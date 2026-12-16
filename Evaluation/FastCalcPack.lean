import FastCalcLimits
import FastCalcEvaluation
import FastCellSetup

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
variable {N s l r : α → ℕ} {addr : ι → ℕ} {i D : ℕ}

/-- Common fixed parameters for all arithmetic pieces. Inputs are
    placed at fixed addresses. The query may overwrite only its output
    and a fixed scratch area, independently of N. -/
structure Pack (E : α → ι → ℤ) (N s l r : α → ℕ) (addr : ι → ℕ) (i D : ℕ) where
  query : Fragment
  prepare : List Fragment
  count : prepare.length = 9
  start : ℕ
  scale : ℕ
  minSize : 2^32 ≤ start
  limits : IndexSet.minimum ≤ scale
  extra : ListExtra E addr i D (caps N) prepare start scale
  eval : Evaluation E N s l r addr i D query start scale

theorem pack (d : Sources E N s l r) (t : ∀ w p, Measured E N s w p)
    (addr : ι → ℕ) (hi : 20 ≤ i) (D : ℕ) : Nonempty (Pack E N s l r addr i D) := by
  obtain ⟨us,b,c,hc,hp⟩ := capList t addr (by omega : 16 ≤ i) D
  obtain ⟨u,b',c',he⟩ := d.evaluation addr hi D
  let B := max (2^32) (max b b')
  let C := max IndexSet.minimum (max c c')
  have hb : b ≤ B := le_max_of_le_right (le_max_left ..)
  have hc' : c ≤ C := le_max_of_le_right (le_max_left ..)
  have hd : b' ≤ B := le_max_of_le_right (le_max_right ..)
  have hf : c' ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨⟨u,us,hc,B,C,le_max_left ..,le_max_left ..,?_,?_⟩⟩
  · intro n hn
    obtain ⟨v,hv,ht⟩ := hp n hn
    refine ⟨v,hv,?_⟩
    intro a c m N w hN hC
    exact ht a c m N w (hb.trans hN) (hc'.trans hC)
  · intro a c m W x hN hC g r R hR haddr hw
    apply (he a c m W x (hd.trans hN) (hf.trans hC) g r R hR haddr hw).weaken
    exact fun T h ↦ ⟨h.1,fun j hj hl ↦ h.2 j hj (by omega)⟩

namespace Pack
variable (p : Pack E N s l r addr i D)

def stages := p.query :: (p.prepare ++ IndexSet.stages)

def ticks (a c : ℕ) := Fragment.total a c p.stages+1

theorem length : p.stages.length = 17 := by
  rw [stages,List.length_cons,List.length_append,p.count]
  rfl

theorem common {c : ℕ} (hc : p.scale ≤ c) :
    ∃ B, ∀ a ≥ B, ∀ n, 2^32 ≤ n →
      Fragment.Room p.stages n (a*precision n) a c :=
  Fragment.common p.stages (IndexSet.positive (p.limits.trans hc))

theorem queryIn : p.query ∈ p.stages := List.mem_cons_self

theorem indexIn {u : Fragment} (h : u ∈ IndexSet.stages) : u ∈ p.stages :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem prepIn {u : Fragment} (h : u ∈ p.prepare) : u ∈ p.stages :=
  List.mem_cons_of_mem _ (List.mem_append_left _ h)

end Pack

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
