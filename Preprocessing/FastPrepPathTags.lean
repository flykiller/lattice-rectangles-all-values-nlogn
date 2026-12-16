import FastPrepPathLine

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

open Line.Nodal
variable {path : α → Nodal.Path} {tip t' : α → Tips} {cond : α → Prop}

structure Tags (E : α → ι → ℤ) (tip : α → Tips) : Prop where
  first : Flag E (fun x ↦ (Codec.tags (tip x)).1)
  second : Flag E (fun x ↦ (Codec.tags (tip x)).2.1)
  a : Num E (fun x ↦ (Codec.tags (tip x)).2.2.1)
  b : Num E (fun x ↦ (Codec.tags (tip x)).2.2.2.1)
  c : Num E (fun x ↦ (Codec.tags (tip x)).2.2.2.2)

namespace Tags
theorem empty : Tags E (fun _ ↦ .empty) :=
  ⟨Z.const 0,Z.const 0,Num.const 0,Num.const 0,Num.const 0⟩

theorem one (a : Num E n) : Tags E (fun x ↦ .one (n x)) :=
  ⟨Z.const 1,Z.const 0,a,Num.const 0,Num.const 0⟩

theorem many (a : Num E n) (b : Num E p) (c : Num E t) :
    Tags E (fun x ↦ .many (n x) (p x) (t x)) :=
  ⟨Z.const 1,Z.const 1,a,b,c⟩

theorem select [∀ x, Decidable (cond x)] (t : Z E (fun x ↦ if cond x then 1 else 0))
    (l : Tags E tip) (r : Tags E t') :
    Tags E (fun x ↦ if cond x then tip x else t' x) := by
  refine ⟨(Z.select t l.first r.first).eq ?_,(Z.select t l.second r.second).eq ?_,
    (Num.select t l.a r.a).eq ?_,(Num.select t l.b r.b).eq ?_,(Num.select t l.c r.c).eq ?_⟩
  all_goals intro x; by_cases h : cond x <;> simp only [h,↓reduceIte]

theorem values (h : Tags (env W) tip) : Values W (fun x ↦ Codec.tips.pack (tip x)) :=
  (Values.single h.first).join ((Values.single h.second).join
    ((Values.single h.a.val).join ((Values.single h.b.val).join (Values.single h.c.val))))

end Tags
end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
