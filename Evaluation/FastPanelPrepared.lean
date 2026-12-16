import FastPanelSlots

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

theorem inputs (g : ℕ) : Inputs (ready g) := by
  constructor
  · exact readArg (i := 9) (f' := Ticket.N) (by decide)
      (fun _ ↦ Or.inr (by omega)) (fun _ _ _ _ h ↦ h.size)
  · exact readArg (i := 12) (f' := fun u ↦ u.N.sqrt) (by decide)
      (fun u ↦ Or.inr (by have := Nat.sqrt_le_self u.N; omega)) (fun _ _ _ _ h ↦ h.root)

theorem sampleArg (g : ℕ) : Num (ready g).env Ticket.s :=
  readArg (i := 10) (by decide) (fun u ↦ Or.inl u.sample.le) (fun _ _ _ _ h ↦ h.sample)

theorem powerArg (g : ℕ) : Num (ready g).env Ticket.j :=
  readArg (i := 11) (by decide) (fun u ↦ Or.inr (activeIndex u.index))
    (fun _ _ _ _ h ↦ h.index)

theorem available (g : ℕ) : (ready g).Span (fun u ↦ 3*u.N+2) (fun u ↦ image u.N g) := by
  have ht : BSize.Linear (fun N ↦ storedBits N g) :=
    ⟨_,fun N _ ↦ storedWidth N g⟩
  obtain ⟨D,t⟩ := (family g ht).uniform
  refine ⟨((Num.const 3).mul (inputs g).input).add (Num.const 2),⟨D,?_⟩,?_⟩
  · intro u _
    exact (t u.N u.large).width
  · intro u m w M hl
    change Loaded g u m M at hl
    exact hl.words

theorem data (g : ℕ) :
    layout.view (ready g) (fun u ↦ prepare u.N g (storedBits u.N g)) :=
  layout.load (available g)

def values (z : Twin) : List ℤ := [z.1.1,z.1.2,z.2.1,z.2.2]

theorem outputs (hi : Inputs W) (ha : layout.view W a)
    (hs : Num W.env m) (hj : Num W.env n) (ht : Shift W.env t)
    (hy : Shift W.env y) (g : ℕ) :
    Outputs W.env (fun x ↦ values (calculate (W.N x) g (y x) (t x) (a x) (m x) (n x))) := by
  have h := fun b ↦ (hi.queryWire ha hs hj ht g b).eval _ hy
  exact Outputs.cons (h false).re (Outputs.cons (h false).im
    (Outputs.cons (h true).re (Outputs.cons (h true).im Outputs.nil)))

theorem produces (g : ℕ) : (ready g).Produces (fun u ↦ values (solve u.N g u.s u.j)) :=
  World.produce (outputs (inputs g) (data g) (sampleArg g) (powerArg g)
    ((inputs g).storedUnit g) ((inputs g).workUnit g) g)

end Rectangles.Analysis.Digits.Fast.Panel
