import FastCanopyIndex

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

def addr (N i : ℕ) := point N i % grid N

theorem addrLt (N i : ℕ) : addr N i < grid N := Nat.mod_lt _ (gridAll N).1

def contribution {A : Type} [Zero A] (N : ℕ) (f : ℕ → ℕ → A) (i : ℕ) : A :=
  if alive N i then f (point N i) (freq N i) else 0

variable {u : ℕ}

theorem reindex {A : Type} [AddCommMonoid A] (hn : 2 ≤ N) (hs : u < grid N) (f : ℕ → ℕ → A) :
    (∑ i ∈ range (slots N), if addr N i = u then contribution N f i else 0) =
      ∑ j ∈ Safe.keys N u, f u j := by
  let good := fun i ↦ alive N i ∧ point N i = u
  have hc : ∀ i, (if addr N i = u then contribution N f i else 0) =
      if good i then f u (freq N i) else 0 := by
    intro i
    by_cases h : alive N i
    · simp only [good,h,addr,Nat.mod_eq_of_lt h.1,contribution,true_and,ite_true]
      split
      · next he => rw [he]
      · rfl
    · simp [contribution,h,good]
  simp_rw [hc]
  rw [← sum_filter]
  refine sum_bij (fun i _ ↦ freq N i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    obtain ⟨hl,ha,he⟩ := mem_filter.mp hi
    exact he ▸ (decoded hn (mem_range.mp hl) ha).1
  · intro i hi j hj he
    obtain ⟨hli,hai,hei⟩ := mem_filter.mp hi
    obtain ⟨hlj,haj,hej⟩ := mem_filter.mp hj
    have hu := (decoded hn (mem_range.mp hli) hai).2
    have hv := (decoded hn (mem_range.mp hlj) haj).2
    rw [hei,he,← hej,hv] at hu
    exact hu.symm
  · intro j hj
    obtain ⟨hl,he,hp,ha⟩ := encoded hn hs hj
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr hl,ha,hp⟩,he⟩

open Line.ZTransform

theorem original (hn : 2 ≤ N) (g : ℕ) (B : Signal.Tables) {r : ℕ} (hg : r ≤ grid N) :
    ∀ u < r, load (Signal.compute N g B r).data u =
      shrink (2^Signal.slack N) (∑ j ∈ Safe.keys N u, Signal.term N g B u j) := by
  induction r with
  | zero => exact fun u hu ↦ by omega
  | succ r ih =>
    intro u hu
    have hr : r < grid N := hg
    have he : Signal.compute N g B (r+1) =
        Signal.nextSample N g B (Sweep.schedule N (Sweep.events N)) r (Signal.compute N g B r) := by
      simp only [Signal.compute,Nat.fold_succ]
    rw [he]
    simp only [Signal.nextSample,load,Array.getD_eq_getD_getElem?,Array.getElem?_push,
      (Signal.follows N g B r).2.2.2]
    by_cases h : u = r
    · subst u
      have hv : Sweep.Valid N r (Signal.compute N g B r).live := by
        rw [(Signal.follows N g B r).1]
        exact (Sweep.invariant hn hr.le).1
      have hh := Signal.sumSelected hn hr (Sweep.nextValid hr hv) (Signal.term N g B r)
      simp only [Sweep.starts,Array.getD_eq_getD_getElem?] at hh
      simp only [ite_true,Option.getD_some,Signal.sample,hh]
    · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]
      exact ih hr.le u (by omega)

theorem sampleEq (hn : 2 ≤ N) (g : ℕ) (B : Signal.Tables) (hs : u < grid N) :
    load (Signal.samples N g B) u = shrink (2^Signal.slack N)
      (∑ i ∈ range (slots N), if addr N i = u then contribution N (Signal.term N g B) i else 0) := by
  rw [reindex hn hs]
  exact original hn g B le_rfl _ hs
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
