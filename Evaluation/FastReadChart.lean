import FastReadColumns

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

namespace Codec
open Calc
variable {γ : Type} {v u : α → γ} {b : α → Prop} [∀ x, Decidable (b x)]

def adapt (d : Codec γ) (V : ∀ {α : Type}, World α → (α → γ) → Prop)
    (h : ∀ {α : Type} {W : World α} {v : α → γ}, d.view W v ↔ V W v) : Codec γ where
  pack := d.pack
  view := V
  const W a := h.mp (d.const W a)
  pull t q := h.mp (d.pull (h.mpr t) q)
  casesOnFlag a l r := h.mp (d.casesOnFlag a (h.mpr l) (h.mpr r))
  load t := h.mp (d.load t)

theorem select (d : Codec γ) (t : Z W.env (fun x ↦ if b x then 1 else 0))
    (l : d.view W v) (r : d.view W u) :
    d.view W (fun x ↦ if b x then v x else u x) := by
  apply d.casesOnFlag (b:=b) t
  · apply d.eq (d.pull l (fun x : Subtype b ↦ x.val))
    intro x
    exact (ite_eq_left x.property).symm
  · apply d.eq (d.pull r (fun x : {x // ¬b x} ↦ x.val))
    intro x
    exact (ite_eq_right x.property).symm

def plane (d : Codec γ) (e : γ) : Codec (Array (Array γ)) := (d.array e).array #[]

theorem two {d : Codec γ} {a : γ} {T : α → Array (Array γ)}
    (z : (d.plane a).view W T) (x : Num W.env n) (y : Num W.env p) (e : γ) :
    d.view W (fun t ↦ ((T t).getD (n t) #[]).getD (p t) e) :=
  nested (e:=a) z x y e

def chartRaw : Codec ChartZ :=
  (((unsigned.pair unsigned).pair vec).pair (vec.pair vec)).via
    (fun c ↦ (((c.s.A,c.s.B),c.s.a,c.s.b),c.o,c.j,c.k))

def chart : Codec ChartZ :=
  chartRaw.adapt (fun W v ↦ Chart W.env v) (by
    intro α W v
    exact ⟨fun h ↦ ⟨h.1.1.1,h.1.1.2,h.1.2.re,h.1.2.im,h.2.1,h.2.2.re,h.2.2.im⟩,
      fun h ↦ ⟨⟨⟨h.A,h.B⟩,⟨h.a,h.b⟩⟩,h.origin,⟨h.j,h.k⟩⟩⟩)

def noChart : ChartZ := ⟨⟨0,0,0,0,0,0,le_rfl⟩,0,0,0⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
