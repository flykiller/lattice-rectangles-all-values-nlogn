import FastReadRoute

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

namespace Route
open Calc Level
variable {N s : α → ℕ} {u : α → VecZ} {C : α → ChartZ}
variable {h j : α → Level.Header}

theorem transpose (c : Chart W.env C) : Chart W.env (fun x ↦ transposeZ (C x)) :=
  ⟨c.B,c.A,c.b,c.a,c.origin,c.k,c.j⟩

theorem square (h : V W.env u) : Z W.env (fun x ↦ Box.sq (u x)) :=
  (h.re.pow 2).add (h.im.pow 2)

def rotated (N s : ℕ) (C : ChartZ) :=
  Box.sq (Box.axisA N s (denominator N) C) <
    Box.sq (Box.axisA N s (denominator N) (transposeZ C))

instance rotatedDecidable (N s : ℕ) (C : ChartZ) : Decidable (rotated N s C) := by
  unfold rotated
  infer_instance

def pick (N s : ℕ) (C : ChartZ) (h j : Level.Header) :=
  if rotated N s C then j else h

theorem orientation (g : Grid W.env N s) (c : Chart W.env C)
    (a : Codec.header.view W h) (b : Codec.header.view W j) :
    Chart W.env (fun x ↦ Box.orient (N x) (s x) (denominator (N x)) (C x)) ∧
    Codec.header.view W (fun x ↦ pick (N x) (s x) (C x) (h x) (j x)) := by
  have t := transpose c
  have ht : Test W (fun x ↦ rotated (N x) (s x) (C x)) :=
    (square (g.axis c.a c.j c.A)).lt (square (g.axis t.a t.j t.A))
  exact ⟨Codec.chart.select (b:=fun x ↦ rotated (N x) (s x) (C x)) ht
    (v:=fun x ↦ transposeZ (C x)) (u:=C) t c,
    Codec.header.select (b:=fun x ↦ rotated (N x) (s x) (C x)) ht b a⟩

theorem key (g : Grid W.env N s) (c : Chart W.env C) :
    let k := fun x ↦ Box.key (N x) (s x) (denominator (N x)) (C x)
    V W.env (fun x ↦ (k x).1) ∧ V W.env (fun x ↦ (k x).2) := by
  have y := g.axis c.a c.j c.A
  exact ⟨g.snap (g.axis c.origin.re c.origin.im (Num.const 1)) y,
    g.snap (g.axis c.b c.k c.B) y⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
