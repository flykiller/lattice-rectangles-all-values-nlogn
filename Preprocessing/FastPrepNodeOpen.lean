import FastPrepNodeOrient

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


namespace Node
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {d' e' i' j' s' m' l' r' a' b' c' : α → ℕ} {k' : ℕ}
variable {C' : α → ChartZ}

open Level
variable {h j : α → Level.Header} {T : α → Box.Store} {N s d : α → ℕ}
def openAt (N s d : ℕ) (T : Box.Store) (c : ChartZ) (h : Level.Header) :=
  (Level.openBox N T c h (Box.key N s d c)).data.2

theorem openAtView (g : Codec.Sizes W N s) (hd : Num W.env d) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (v : Codec.header.view W h) :
    Codec.block.view W (fun x ↦ openAt (N x) (s x) (d x) (T x) (C x) (h x)) := by
  let k := fun x ↦ Box.key (N x) (s x) (d x) (C x)
  let a := fun x ↦ Level.pageC (T x) (h x).shape
  let z := fun x ↦ Series.Counted.mk (a x).data.pages (a x).reads
  let b := fun x ↦ Level.plane (N x) (z x) (k x).1 #[]
  let r := fun x ↦ Level.plane (N x) (b x) (k x).2 #[]
  obtain ⟨hl,hr⟩ := Rational.key ⟨g.grid,hd⟩ c
  have hb : (Codec.rows.plane #[]).view W (fun x ↦ (b x).data) :=
    Route.plane (d:=Codec.rows.plane #[]) (e:=#[]) (t:=z) (Route.pageC t v) g hl #[]
  have hu : Codec.rows.view W (fun x ↦ (r x).data) :=
    Route.plane (d:=Codec.rows) (e:=#[]) (t:=b) hb g hr #[]
  exact Route.fetchC (r:=r) (q:=fun x ↦ (h x).address.code) c.A hu v.2.1

def oriented (N s d : ℕ) (c : ChartZ) := Box.orient N s d c

def locate (N s d : ℕ) (T : Box.Store) (c : ChartZ) (h j : Level.Header) :=
  openAt N s d T (oriented N s d c) (pick N s d c h j)

theorem locateView (g : Codec.Sizes W N s) (hd : Num W.env d) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (a : Codec.header.view W h) (b : Codec.header.view W j) :
    Chart W.env (fun x ↦ oriented (N x) (s x) (d x) (C x)) ∧
    Codec.address.view W (fun x ↦ (pick (N x) (s x) (d x) (C x) (h x) (j x)).address) ∧
    Codec.block.view W (fun x ↦ locate (N x) (s x) (d x) (T x) (C x) (h x) (j x)) := by
  obtain ⟨hc,hh⟩ := orientation ⟨g.grid,hd⟩ c a b
  exact ⟨hc,hh.2,openAtView g hd hc t hh⟩

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
