import FastReadCodec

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
variable {γ δ : Type} {A B : α → List ℤ}

theorem Span.tail (h : W.Span n (fun x ↦ f x :: A x)) :
    W.Span (fun x ↦ n x+1) A := by
  apply h.slice (Num.const 1)
  intro x i z hz
  rw [Nat.add_comm 1 i]
  exact hz

theorem Span.head (h : W.Span n (fun x ↦ f x :: A x)) : Z W.env f :=
  h.read (Num.const 0) (fun _ ↦ rfl)

def join (a b : List ℤ) := (a.length:ℤ) :: (a ++ b)

theorem Span.split (h : W.Span n (fun x ↦ join (A x) (B x))) :
    W.Span (fun x ↦ n x+1) A ∧ W.Span (fun x ↦ n x+1+(A x).length) B := by
  unfold join at h
  have ha : Num W.env (fun x ↦ (A x).length) := h.head
  exact ⟨h.tail.fst,h.tail.snd ha⟩

namespace Codec

def pair (d : Codec γ) (e : Codec δ) : Codec (γ × δ) where
  pack v := join (d.pack v.1) (e.pack v.2)
  view W v := d.view W (fun x ↦ (v x).1) ∧ e.view W (fun x ↦ (v x).2)
  const W v := ⟨d.const W v.1,e.const W v.2⟩
  pull h q := ⟨d.pull h.1 q,e.pull h.2 q⟩
  casesOnFlag h l r := ⟨d.casesOnFlag h l.1 r.1,e.casesOnFlag h l.2 r.2⟩
  load h := ⟨d.load h.split.1,e.load h.split.2⟩

theorem pairLength (d : Codec γ) (e : Codec δ) (v : γ × δ) :
    ((d.pair e).pack v).length = (d.pack v.1).length + (e.pack v.2).length + 1 := by
  simp only [pair,join,List.length_cons,List.length_append]

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
