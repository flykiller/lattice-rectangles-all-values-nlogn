import FastPrepNodeNear
import FastReadTasks
import FastEvalAddress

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

open Level Direct NodeEval
variable {v' : α → Direct.Payload} {z' : α → NearPacket} {t' : α → ℕ}
variable {u' : α → Leaf} {h' : α → Cache}
open Nodal (orders)

theorem fetch (g : Rational W.env n s' m') (h : Codec.cache.view W h')
    (t : Num W.env l') :
    Codec.leaf.view W
      (fun x ↦ Short.fetchZ (n x) (h' x) (s' x) (m' x) (l' x)) := by
  have a := g.horizontal (g.sample.val.mul t.val) (Num.const 1)
  have b := g.toGrid.vertical t
  have c := g.horizontal g.sample.val g.width
  have i := (a.add ((Num.const 8193).mul (g.radius.pow 3)).val).toNat
  have j := (b.add (Z.const 16385)).toNat
  have k := (c.add ((Num.const 16385).mul (g.radius.pow 5)).val).toNat
  have r := Codec.two (d := Codec.leaf.array Codec.blank) (a := #[]) h i j #[]
  exact Codec.atIndex r k Codec.blank

theorem leafJob (g : Rational W.env n s' m') (l : Num W.env l') (d : Num W.env d')
    (h : Codec.leaf.view W u') :
    Route.JobView W (fun x ↦ pickJob (n x) (t' x) (s' x) (m' x)
      (.whole (l' x) (d' x) (u' x))) :=
  Route.tasks g.sample.val g.den.val
    (Route.translate l (Codec.atIndex (d := Codec.tips) (e := .empty) h.1 d .empty))

theorem focusedJob (g : Rational W.env n s' m') (f : Grid W.env n t')
    (hd : Num W.env d') (h : Route.Near W k k' z') :
    Route.JobView W (fun x ↦ pickJob (n x) (t' x) (s' x) (m' x)
      (.focused (d' x) (z' x))) := by
  obtain ⟨b,c,z,t,he,hb,_,_,ht⟩ := h
  have x := Z.select (p := fun x ↦ b x = true) hb g.sample.val (Route.slope f hd)
  have y := Z.select (p := fun x ↦ b x = true) hb g.den.val
    ((Z.const 2).mul (Route.cellCount f hd))
  apply (Route.tasks x y ht).eq
  intro i
  simp only [he i]
  by_cases hh : b i = true <;> simp only [hh,↓reduceIte] <;> rfl

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
