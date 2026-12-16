import FastReadPair
import FastCalcNat

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

/-- A proof that a field is present includes bounds on its value and
    on the actual address. It need not say how to obtain the address. -/
structure Field (W : World α) (n : α → ℕ) (f : α → ℤ) : Prop where
  narrow : W.Narrow f
  stored : ∀ x {m w : ℕ} {M : Mem w}, W.loaded x m M →
    n x < m ∧ M (n x) = (f x:Word w)

theorem Field.read (h : W.Field n f) (hn : Calc.Num W.env n) : W.Reads f := by
  refine ⟨h.narrow,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := (realize hn.val).build k hk
  refine ⟨u.seq (follow k k),max (k+1) L,C,?_⟩
  intro x hL a c w m s M hC hz hr h₁
  apply (t x (by omega) hC hz hr h₁).seq
  rintro r R hr' ⟨he,hk'⟩
  obtain ⟨hb,hf⟩ := h.stored x (W.keep hk h₁ hk')
  rw [Int.cast_natCast] at he
  have hh : k < W.N x := by omega
  apply (followSpec hr' hh hh hb he).weaken
  rintro T ⟨ht,hs⟩
  exact ⟨ht.trans hf,hk'.chain (Keeps.single hh (fun i _ ↦ hs i)) le_rfl⟩

theorem Field.z (h : W.Field n f) (hn : Calc.Num W.env n) : Calc.Z W.env f :=
  (h.read hn).z

theorem Field.num (h : W.Field n (fun x ↦ (p x:ℤ))) (hn : Calc.Num W.env n) :
    Calc.Num W.env p := h.z hn

theorem Field.pull (h : W.Field n f) (q : β → α) :
    (W.pull q).Field (fun y ↦ n (q y)) (fun y ↦ f (q y)) := by
  obtain ⟨D,t⟩ := h.narrow
  exact ⟨⟨D,fun y ↦ t (q y)⟩,fun y ↦ h.stored (q y)⟩

theorem pullZ (h : Calc.Z W.env f) (q : β → α) :
    Calc.Z (W.pull q).env (fun y ↦ f (q y)) := ((realize h).pull q).z

theorem pullNum (h : Calc.Num W.env n) (q : β → α) :
    Calc.Num (W.pull q).env (fun y ↦ n (q y)) := pullZ h.val q

theorem followTwo {q : α → ℕ} (a : Calc.Num W.env n)
    (b : W.Field n (fun x ↦ (p x:ℤ))) (d : Calc.Num W.env q)
    (v : W.Field (fun x ↦ p x + q x) f) : W.Reads f :=
  v.read ((b.num a).add d)

end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
