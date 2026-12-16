import FastCellSuite
import FastCellBox
import FastCellRange

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.IndexSet
open Line Line.Fixed Level
variable {u : Fragment} {P : Mem w → Prop}

def stages := [Front.run,SingleRead.run,RequestRead.fromTips false,
  RequestRead.fromTips true,BoxRead.run,Positions.run,Corner.run]

def minimum := max (max (max Leaf.divisionScale SingleRead.base)
    (max (RequestRead.budget false) (RequestRead.budget true)))
    (max BoxRead.base (max Positions.base Corner.base))

structure Limits (c : ℕ) : Prop where
  endpoints : Leaf.divisionScale ≤ c
  point : SingleRead.base ≤ c
  row : ∀ cell, RequestRead.budget cell ≤ c
  box : BoxRead.base ≤ c
  ranks : Positions.base ≤ c
  tips : Corner.base ≤ c

theorem limits (hc : minimum ≤ c) : Limits c := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp hc
  obtain ⟨hp,hq⟩ := max_le_iff.mp hl
  obtain ⟨hd,hb⟩ := max_le_iff.mp hp
  obtain ⟨hf,ht⟩ := max_le_iff.mp hq
  obtain ⟨he,hg⟩ := max_le_iff.mp hr
  obtain ⟨hn,hs⟩ := max_le_iff.mp hg
  exact ⟨hd,hb,fun b ↦ by cases b; exact hf; exact ht,he,hn,hs⟩

theorem positive (hc : minimum ≤ c) : 0 < c := by
  have ht := (limits hc).ranks
  exact lt_of_lt_of_le (by unfold Positions.base; positivity) ht

theorem common (hc : minimum ≤ c) :
    ∃ B, ∀ a ≥ B, ∀ N, 2^32 ≤ N →
      Limits c ∧ Fragment.Room stages N (a*precision N) a c := by
  obtain ⟨B,hb⟩ := Fragment.common stages (positive hc)
  exact ⟨B,fun a ha N hn ↦ ⟨limits hc,hb a ha N hn⟩⟩

def executes (u : Fragment) (a c m N : ℕ) (s : Bank w) (M : Mem w) (P : Mem w → Prop) :=
  Fits (u.code a c).program N w m ∧
  ∃ (st : State w) (t b : ℕ),
    Runs (u.code a c).program m (⟨0,s,M⟩ : State w) st t b ∧
      t ≤ Fragment.total a c stages + 1 ∧ b ≤ 6*w*t ∧ Ready m N st.reg st.mem ∧ P st.mem

theorem execute (g : Fragment.Room stages N w a c) (hu : u ∈ stages)
    (h : Ready m N s M) (ht : u.Works a c m N s M P) : executes u a c m N s M P := by
  obtain ⟨hf,st,t,b,hr,hk,hb,hs,hp⟩ := g.finish hu h ht
  exact ⟨hf,st,t,b,hr,hk.trans (Nat.succ_le_succ (Fragment.part hu a c)),hb,hs,hp⟩

theorem uniform :
    ∃ c a K : ℕ, 0 < c ∧ 0 < a ∧ Limits c ∧
    ∀ N, 2^32 ≤ N → Size N (a*precision N) a c ∧ 7 ≤ a ∧
    ∀ m (s : Bank (a*precision N)) (M : Mem (a*precision N)), Ready m N s M →
      ∀ u ∈ stages, ∀ P, u.Works a c m N s M P →
      Fits (u.code a c).program N (a*precision N) m ∧
      ∃ (st : State (a*precision N)) (t b : ℕ),
        Runs (u.code a c).program m (⟨0,s,M⟩ : State (a*precision N)) st t b ∧
          t ≤ K ∧ b ≤ 6*(a*precision N)*t ∧ Ready m N st.reg st.mem ∧ P st.mem := by
  obtain ⟨B,hb⟩ := common (le_refl minimum)
  let a := B+1
  refine ⟨minimum,a,Fragment.total a minimum stages+1,positive le_rfl,Nat.succ_pos B,
    limits le_rfl,?_⟩
  intro N hn
  have h := (hb a (Nat.le_succ B) N hn).2
  exact ⟨h.size,h.lower,fun _ _ _ hr _ hu _ ht ↦ execute h hu hr ht⟩

end Cells.IndexSet
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
