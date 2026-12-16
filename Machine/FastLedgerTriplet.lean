import FastLedgerInverse

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}
variable {F : α → LineData} {u v : α → Digits.Code}

def tape := (Spectrum.layout.via LineData.first).both
    ((Spectrum.layout.via LineData.second).both (Spectrum.layout.via LineData.third))

def cost (s : Spec) := 17*s.L*(s.m+1)

theorem tapeMeasure : Measured tape := by
  have hw (d e : Codec LineData) (h : Measured e) : Measured (d.both e) :=
    Measured.via (Measured.pair h d) _
  intro α W n V h
  exact hw (Spectrum.layout.via LineData.first) _ (hw (Spectrum.layout.via LineData.second) _
    (Measured.via Spectrum.measure LineData.third)) (a':=V) h

theorem tapeWords (u : LineData) : (tape.pack u).length = 18*u.cfg.L+17 := by
  change (World.join (Spectrum.layout.pack u.first)
    (World.join (Spectrum.layout.pack u.second) (Spectrum.layout.pack u.third))).length = _
  simp only [World.join,List.length_cons,List.length_append,Spectrum.space]
  change 6*u.cfg.L+5+(6*u.cfg.L+5+(6*u.cfg.L+5)+1)+1 = _
  omega

theorem computed {R : α → Spectrum.Job} (h : Access W R) :
    Issued W (fun x ↦ Spectrum.layout.pack (R x))
      (fun x ↦ 17*(R x).length*((R x).depth+1)) :=
  ⟨h.program.emit,h.small⟩

theorem ReadyLine.execute (h : ReadyLine W F) :
    Issued W (fun x ↦ tape.pack (F x)) (fun x ↦ cost (F x).cfg+(cost (F x).cfg+cost (F x).cfg+1)+1) := by
  refine Issued.next (F:=Spectrum.layout) (f:=fun x ↦ (F x).first)
    (t:=fun x ↦ cost (F x).cfg) (r:=fun x ↦ cost (F x).cfg + cost (F x).cfg + 1)
    (ys:=fun x ↦ World.join (Spectrum.layout.pack (F x).second) (Spectrum.layout.pack (F x).third))
    (computed h.first) Spectrum.measure ?_
  intro β U q v hl
  refine Issued.next (F:=Spectrum.layout) (f:=fun y ↦ (F (q y)).second)
    (t:=fun y ↦ cost (F (q y)).cfg) (r:=fun y ↦ cost (F (q y)).cfg)
    (ys:=fun y ↦ Spectrum.layout.pack (F (q y)).third)
    (computed (h.extend v).second) Spectrum.measure ?_
  intro γ T l w hr
  exact computed ((h.extend (w.trans v)).third ((Spectrum.done (R:=fun y ↦ (F (q y)).first) hl).extend w)
    (Spectrum.done (R:=fun y ↦ (F (q (l y))).second) hr))

theorem result (h : Packed W tape F) :
    Packed W Codec.vecList (fun x ↦ (F x).inverse.data) := by
  have v := Packed.split (e:=Spectrum.layout) (d:=Spectrum.layout.pair Spectrum.layout)
    (z:=fun x ↦ ((F x).first,(F x).second,(F x).third)) h
  exact Spectrum.done (R:=fun x ↦ (F x).third) (Packed.split v.2).2

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
