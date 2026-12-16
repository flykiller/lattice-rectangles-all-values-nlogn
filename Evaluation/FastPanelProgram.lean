import FastPanelPrepared

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

open CyclicRow.Ram.Flow (Mem)
open Rectangles.Paper (Fits Runs State)
variable {w : ℕ}

def recovered (M : Mem w) : Twin :=
  ((CyclicRow.Ram.decode (M 20),CyclicRow.Ram.decode (M 21)),
    (CyclicRow.Ram.decode (M 22),CyclicRow.Ram.decode (M 23)))

theorem recovery {M : Mem w} {z : Twin} (h : Batch.results M 20 (values z)) :
    recovered M = z := by
  simp only [values,Batch.results] at h
  exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2.1)

def AccuratePair (g : ℕ) (u : Ticket) (M : Mem w) : Prop :=
  let v := recovered M
  let z := safePoint u.N u.s^u.j
  ‖unpack (work u.N g) v.1 - Window.W (slope u.N) (Analysis.order u.N) z‖ ≤
    stepSize (g*precision u.N) ∧
  ‖unpack (work u.N g) v.2 - Window.dotW (slope u.N) (Analysis.order u.N) z‖ ≤
    stepSize (g*precision u.N)

theorem confirmed (u : Ticket) {M : Mem w} (he : recovered M = solve u.N g u.s u.j) :
    AccuratePair g u M := by
  unfold AccuratePair
  rw [he]
  exact simultaneous u.large u.index u.selected g

theorem fixedProgram (g : ℕ) :
    ∃ (v : Fragment) (L c B : ℕ), 0 < c ∧
      ∀ a ≥ B, ∀ u : Ticket, L ≤ u.N → ∀ m (s : CyclicRow.Ram.Bank (a*precision u.N)) M,
        CyclicRow.Ram.Flow.Cells.Ready m u.N s M → Loaded g u m M →
        Fits (v.code a c).program u.N (a*precision u.N) m ∧
        ∃ (st : State (a*precision u.N)) (t b : ℕ),
          Runs (v.code a c).program m (⟨0,s,M⟩ : State (a*precision u.N)) st t b ∧
          t ≤ v.cost a c + 1 ∧ b ≤ 6*(a*precision u.N)*t ∧
          recovered st.mem = solve u.N g u.s u.j ∧ AccuratePair g u st.mem ∧
          CyclicRow.Ram.Flow.Cells.Ready m u.N st.reg st.mem ∧ Loaded g u m st.mem ∧ Keeps u.N 20 M st.mem := by
  obtain ⟨v,L,C,z⟩ := produces g 20 le_rfl
  obtain ⟨B,hb⟩ := v.finish (Nat.succ_pos C)
  refine ⟨v,L,C+1,B,by omega,?_⟩
  intro a ha u hl m s M hr ht
  obtain ⟨hd,hf⟩ := hb a ha
  have hw : Size u.N (a*precision u.N) a (C+1) := ⟨u.large,by omega,hd,rfl⟩
  obtain ⟨h,st,k,b,hk,hb',hc,hr',he,hs⟩ :=
    hf _ u.large m s M _ hr (z u hl (by omega) hw hr ht)
  have he' := recovery he
  exact ⟨h,st,k,b,hk,hb',hc,he',confirmed u he',hr',ht.keep le_rfl hs,hs⟩

end Rectangles.Analysis.Digits.Fast.Panel
