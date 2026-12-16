import FastPrepNodeAt

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 188000
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Direction.table Direction.store Direction.computed Catalogue.bank Level.prepare
  Direct.bits RadialNode.nodes RegData.vector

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

inductive Loaded (W : World α) : (α → Direct.Payload) → Prop
  | leaf {l d : α → ℕ} {a : α → Leaf} (hl : Num W.env l) (hd : Num W.env d)
      (ha : Codec.leaf.view W a) : Loaded W (fun x ↦ .whole (l x) (d x) (a x))
  | focus {k : α → ℕ} {a : α → NearPacket} (hk : Num W.env k)
      (ha : Route.Near W orders Build.Q a) : Loaded W (fun x ↦ .focused (k x) (a x))

theorem Loaded.job (v : Loaded W v') (g : Rational W.env n s' m') (f : Grid W.env n t') :
    Route.JobView W (fun x ↦ pickJob (n x) (t' x) (s' x) (m' x) (v' x)) := by
  cases v with
  | leaf hl hd ha => exact leafJob g hl hd ha
  | focus hk ha => exact focusedJob g f hk ha

theorem whole (g : Rational W.env n s' m') (w : Bool)
    (t : Codec.cache.view W (fun x ↦ LeafBank.material (n x) w))
    (hl : Num W.env l') (hr : Num W.env r') :
    Loaded W (fun x ↦ Direct.loadAt (Direct.sources (n x)) (n x) (t' x) w
      (s' x) (m' x) (.whole (l' x) (r' x))) := by
  simp only [atLeaf]
  exact .leaf hl (hr.sub hl) (fetch g t hl)

theorem focus (g : Codec.Sizes W n s') (hm : Num W.env m') (w : Bool)
    (u : Codec.boxes.view W (fun x ↦ Charts.table (n x)))
    (hk : Num W.env d')
    (v : Codec.plan.view W (fun x ↦ Level.prepare (n x) (Charts.table (n x))
      (t' x) (d' x) (l' x) (r' x))) :
    Loaded W (fun x ↦ Direct.loadAt (Direct.sources (n x)) (n x) (t' x) w
      (s' x) (m' x) (.focused (d' x) (l' x) (r' x))) := by
  simp only [atFocus]
  exact .focus hk (nearView g hm u v orders Build.Q)

end Node
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
