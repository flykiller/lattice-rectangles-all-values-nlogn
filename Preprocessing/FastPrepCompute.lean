import FastPrepWork

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


theorem Computes.eq (h : Computes W f) (he : ∀ x, f x = g x) :
    Computes W g := (funext he) ▸ h

theorem Computes.pair (hf : Computes W f) (hg : Computes W g)
    (o : Binary) (hv : ∀ x, o.valid (g x)) :
    Computes W (fun x ↦ o.value (f x) (g x)) := by
  obtain ⟨D,hD⟩ := narrowPair hf.narrow hg.narrow
  constructor
  · refine ⟨2*D+2,?_⟩
    intro x hn
    obtain ⟨h1,h2⟩ := hD x hn
    have hp : 0 < precision (W.N x) := Nat.clog_pos (by decide) (by omega)
    refine (o.small h1 h2 (hv x)).up ?_
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · intro k hk
    obtain ⟨u,L,C,h₁⟩ := hf.build k hk
    obtain ⟨v,R,B,h₂⟩ := hg.build (k+1) (by omega)
    refine ⟨u.seq (v.seq (World.combine o k)),max (k+2) (max L R),max (D+3) (max C B),?_⟩
    intro x hL a c w m s M hC hz hr h
    obtain ⟨h1,h2⟩ := hD x hz.large
    apply (h₁ x (by omega) (by omega) hz hr h).seq
    rintro t T ht ⟨hT,st⟩
    apply (h₂ x (by omega) (by omega) hz ht (W.keep hk h st)).seq
    rintro r U hu ⟨hU,su⟩
    have hl := (su k (by omega) (Or.inl (Nat.lt_succ_self _))).trans hT
    have hj : k+1 < W.N x := by omega
    obtain ⟨_,_,_,ha,hb,hr',he,hs⟩ :=
      binarySpec (i:=k) (j:=k+1) (k:=k) o hz hu (by omega) hj (by omega) hl hU h1 h2
        (hv x) (precRoom hz.large (by omega))
    exact ⟨_,_,_,ha,hb.trans (Nat.le_mul_of_pos_right _ (precisionPos _)),hr',he,(st.chain su (by omega)).chain
      (Keeps.single (by omega) hs) le_rfl⟩

theorem expression (W : World α) (e : Formula {f : α → ℤ // Computes W f})
    (h : ∀ x, e.valid ((env W) x)) : Computes W (fun x ↦ e.eval ((env W) x)) := by
  induction e with
  | input i => exact i.property
  | nat n => exact fast (W.readNat n)
  | pair o l r il ir =>
    exact (il (fun x ↦ (h x).1)).pair (ir (fun x ↦ (h x).2.1)) o (fun x ↦ (h x).2.2)

theorem realize (h : Calc.Z (env W) f) : Computes W f := by
  obtain ⟨e,he⟩ := h
  exact (expression W e (fun x ↦ (he x).1)).eq (fun x ↦ (he x).2)

theorem transport (d : Frame.Extends U W q) (h : Z (env W) f) :
    Z (env U) (fun y ↦ f (q y)) := by
  obtain ⟨⟨D,t⟩,s⟩ := realize h
  apply Computes.z
  refine ⟨⟨D,?_⟩,?_⟩
  · intro y
    rw [d.size]
    exact t _
  · intro k hk
    obtain ⟨u,L,C,v⟩ := s k hk
    refine ⟨u,L,C,?_⟩
    intro y hl a c w m s M hc g hr hm
    rw [d.size] at hl g hr ⊢
    exact v _ hl hc g hr (d.use hm)

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
