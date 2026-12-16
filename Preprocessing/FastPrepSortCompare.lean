import FastPrepSortFlags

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


namespace Sorting
open Line.Build
variable {slope flip : Bool}

variable {ι : Type} {E : α → ι → ℤ} {tasks : α → Job} {J : Job} {x₀ y₀ : α → VecZ}
variable {c₁ c₂ : α → Bool} {idx best prev : α → ℕ}

namespace Job

def cmp (J : Job) (slope flip : Bool) (x y : VecZ) : Bool :=
  if slope then Box.leSlope y.1 y.2 x
  else decide (surrogate J.b (J.u,flip) x ≤ surrogate J.b (J.u,flip) y)

def before (J : Job) (slope flip : Bool) (i j : ℕ) :=
  List.zipIdxLE (J.cmp slope flip) (J.atIndex slope i,i) (J.atIndex slope j,j)

theorem atPos (J : Job) (i : ℕ) : 0 < (J.atIndex true i).1 := by
  simp only [atIndex,ite_true,Direction.shift,point]
  exact add_pos_of_nonneg_of_pos (Int.natCast_nonneg _) (by decide)

theorem trans (J : Job) (slope flip : Bool) :
    ∀ x y z, J.cmp slope flip x y → J.cmp slope flip y z → J.cmp slope flip x z := by
  cases slope
  · simp only [cmp,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    exact fun _ _ _ ↦ le_trans
  · simp only [cmp,ite_true,Box.leSlopeEq]
    exact fun _ _ _ ↦ le_trans

theorem total (J : Job) (slope flip : Bool) :
    ∀ x y, (J.cmp slope flip x y || J.cmp slope flip y x) = true := by
  cases slope
  · simp only [cmp,Bool.false_eq_true,ite_false,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ ↦ le_total _ _
  · simp only [cmp,ite_true,Bool.or_eq_true,Box.leSlopeEq]
    exact fun _ _ ↦ le_total _ _

end Job

structure Params (E : α → ι → ℤ) (tasks : α → Job) : Prop where
  a : Num E (fun x ↦ (tasks x).a)
  b : Num E (fun x ↦ (tasks x).b)
  q : V E (fun x ↦ (tasks x).u)

namespace Params

theorem count (h : Params E tasks) (slope : Bool) :
    Num E (fun x ↦ (tasks x).len slope) := by
  cases slope
  · exact (h.a.add (Num.const 1)).mul (h.b.add (Num.const 1))
  · exact (h.b.add (Num.const 1)).mul
      ((((Num.const 2).mul h.a).add (Num.const 2)).add (Num.const 1))

theorem pointNum (h : Num E n) (i : Num E idx) : V E (fun x ↦ point (n x) (idx x)) :=
  ⟨(i.div (h.add (Num.const 1))).val,(i.mod (h.add (Num.const 1))).val⟩

theorem atNum (h : Params E tasks) (slope : Bool) (i : Num E idx) :
    V E (fun x ↦ (tasks x).atIndex slope (idx x)) := by
  cases slope
  · exact pointNum h.b i
  · have u := pointNum (((Num.const 2).mul h.a).add (Num.const 2)) i
    exact ⟨u.re.add (Z.const 1),(u.im.sub h.a.val).sub (Z.const 1)⟩

theorem scoreNum (h : Params E tasks) (flip : Bool) (v : V E x₀) :
    Z E (fun x ↦ surrogate (tasks x).b ((tasks x).u,flip) (x₀ x)) := by
  have t := ((h.b.val.add (Z.const 1)).mul
    ((h.q.re.mul v.re).add (h.q.im.mul v.im))).add v.im
  cases flip
  · exact t
  · exact t.neg

theorem comparison (h : Params E tasks) (slope flip : Bool) (i : Num E idx) (j : Num E best) :
    Flag E (fun x ↦ (tasks x).cmp slope flip ((tasks x).atIndex slope (idx x))
      ((tasks x).atIndex slope (best x))) := by
  cases slope
  · exact flagLe (h.scoreNum flip (h.atNum false i)) (h.scoreNum flip (h.atNum false j))
  · exact slopeLe (h.atNum true i) (h.atNum true j) (fun _ ↦ Job.atPos _ _) (fun _ ↦ Job.atPos _ _)

end Params
end Sorting
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
