import FastReadPage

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
variable {N s : α → ℕ} {u : α → VecZ}
variable {h j : α → Level.Header} {C : α → ChartZ} {T : α → Box.Store}

def openAt (N s : ℕ) (T : Box.Store) (c : ChartZ) (h : Level.Header) :=
  (Level.openBox N T c h (Box.key N s (denominator N) c)).data.2

theorem openAtView (g : Codec.Sizes W N s) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (v : Codec.header.view W h) :
    Codec.block.view W (fun x ↦ openAt (N x) (s x) (T x) (C x) (h x)) := by
  let k := fun x ↦ Box.key (N x) (s x) (denominator (N x)) (C x)
  let a := fun x ↦ Level.pageC (T x) (h x).shape
  let z := fun x ↦ Series.Counted.mk (a x).data.pages (a x).reads
  let b := fun x ↦ Level.plane (N x) (z x) (k x).1 #[]
  let r := fun x ↦ Level.plane (N x) (b x) (k x).2 #[]
  obtain ⟨hl,hr⟩ := key g.grid c
  have hb : (Codec.rows.plane #[]).view W (fun x ↦ (b x).data) :=
    plane (d:=Codec.rows.plane #[]) (e:=#[]) (t:=z) (pageC t v) g hl #[]
  have hu : Codec.rows.view W (fun x ↦ (r x).data) :=
    plane (d:=Codec.rows) (e:=#[]) (t:=b) hb g hr #[]
  exact fetchC (r:=r) (q:=fun x ↦ (h x).address.code) c.A hu v.2.1

def oriented (N s : ℕ) (c : ChartZ) := Box.orient N s (denominator N) c

def locate (N s : ℕ) (T : Box.Store) (c : ChartZ) (h j : Level.Header) :=
  openAt N s T (oriented N s c) (pick N s c h j)

theorem locateView (g : Codec.Sizes W N s) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (a : Codec.header.view W h) (b : Codec.header.view W j) :
    Chart W.env (fun x ↦ oriented (N x) (s x) (C x)) ∧
    Codec.address.view W (fun x ↦ (pick (N x) (s x) (C x) (h x) (j x)).address) ∧
    Codec.block.view W (fun x ↦ locate (N x) (s x) (T x) (C x) (h x) (j x)) := by
  obtain ⟨hc,hh⟩ := orientation g.grid c a b
  exact ⟨hc,hh.2,openAtView g hc t hh⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
