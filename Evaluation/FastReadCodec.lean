import FastReadSpan
import FastCalcVec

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

open Calc
variable {γ δ : Type}

/-- An encoding includes proofs for constants, changes of input, conditionals
    and reading a stored value. The view can expose only the needed fields. -/
structure Codec (γ : Type) where
  pack : γ → List ℤ
  view : ∀ {α : Type}, World α → (α → γ) → Prop
  const : ∀ {α : Type} (W : World α) (v : γ), view W (fun _ ↦ v)
  pull : ∀ {α β : Type} {W : World α} {v : α → γ}, view W v →
    ∀ q : β → α, view (W.pull q) (fun y ↦ v (q y))
  casesOnFlag : ∀ {α : Type} {W : World α} {b : α → Prop} [∀ x, Decidable (b x)]
    {v : α → γ}, Z W.env (fun x ↦ if b x then 1 else 0) →
      view (W.restrict b) (fun y ↦ v y.val) →
      view (W.restrict (fun x ↦ ¬b x)) (fun y ↦ v y.val) → view W v
  load : ∀ {α : Type} {W : World α} {v : α → γ} {n : α → ℕ},
    W.Span n (fun x ↦ pack (v x)) → view W v

namespace Codec
variable {d : Codec γ} {u v : α → γ}

theorem eq (d : Codec γ) (h : d.view W u) (e : ∀ x, u x = v x) : d.view W v :=
  (funext e) ▸ h

def signed : Codec ℤ where
  pack z := [z]
  view W := Z W.env
  const _ z := Z.const z
  pull h q := pullZ h q
  casesOnFlag h l r := branches h l r
  load h := h.read (Num.const 0) (fun _ ↦ rfl)

def unsigned : Codec ℕ where
  pack z := [(z:ℤ)]
  view W := Num W.env
  const _ z := Num.const z
  pull h q := pullNum h q
  casesOnFlag h l r := branchNum h l r
  load h := h.read (Num.const 0) (fun _ ↦ rfl)

def via (d : Codec γ) (project : δ → γ) : Codec δ where
  pack v := d.pack (project v)
  view W v := d.view W (fun x ↦ project (v x))
  const W v := d.const W (project v)
  pull h q := d.pull h q
  casesOnFlag h l r := d.casesOnFlag h l r
  load h := d.load h

def flag : Codec Bool := signed.via (fun v ↦ if v then 1 else 0)

def vec : Codec VecZ where
  pack v := [v.1,v.2]
  view W := V W.env
  const _ v := V.const v
  pull h q := ⟨pullZ h.re q,pullZ h.im q⟩
  casesOnFlag h l r := ⟨branches h l.re r.re,branches h l.im r.im⟩
  load h := ⟨h.read (Num.const 0) (fun _ ↦ rfl),h.read (Num.const 1) (fun _ ↦ rfl)⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
