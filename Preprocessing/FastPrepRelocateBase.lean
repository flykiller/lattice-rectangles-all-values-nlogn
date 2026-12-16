import FastPrepAssemblyWhole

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


namespace Relocate
open Cells.Setup.Frame Directory Assembly

noncomputable def width (N : ℕ) := (words N).length
noncomputable def fromAddr (N : ℕ) := divisionSpace N+1+(prep.pack N).length
noncomputable def limit (N : ℕ) := divisionSpace N+(whole.pack N).length

theorem limitEq (N : ℕ) : fromAddr N + width N = limit N := by
  rw [fromAddr,width,limit,Assembly.whole,Initial.bothLength,words]
  omega

theorem above (N : ℕ) : divisionSpace N ≤ fromAddr N :=
  (Nat.le_succ _).trans (Nat.le_add_right _ _)

theorem finalRoom (N : ℕ) : extent N ≤ limit N := by
  rw [← limitEq]
  exact Nat.add_le_add_right (above N) _

theorem gap (hn : 2^32 ≤ N) (hj : j ≤ 2) : base N+j < divisionSpace N := by
  have := baseBelow N
  omega

def AtStart (X : Frame α) :=
  X.Contains (fun x ↦ divisionSpace (X.N x)) (fun x ↦ whole.pack (X.N x))

theorem destination (X : Frame α) : Num X.world.env (fun x ↦ divisionSpace (X.N x)) :=
  ((Num.const 3).mul X.input).add (Num.const 2)

theorem AtStart.span (s : AtStart X) :
    X.world.Span (fun x ↦ fromAddr (X.N x)) (fun x ↦ words (X.N x)) := by
  obtain ⟨D,g⟩ := wholeBound.digits.uniform
  have hh : X.world.Span (fun x ↦ divisionSpace (X.N x))
      (fun x ↦ World.join (prep.pack (X.N x)) (words (X.N x))) :=
    Contains.span s (destination X) ⟨D,fun x hx ↦ (g _ hx).width⟩
  exact hh.split.2

theorem AtStart.length (s : AtStart X) : Num X.world.env (fun x ↦ width (X.N x)) :=
  directoryBound.measured (a' := X.N) s.span

theorem AtStart.extent (s : AtStart X) (x : α) (hx : X.Sound x) :
    limit (X.N x) ≤ X.space x :=
  Contains.high s x hx

theorem AtStart.word (s : AtStart X) (hx : X.Sound x) {z : ℤ}
    (hi : (words (X.N x))[i]? = some z) : X.data x (fromAddr (X.N x)+i) = z := by
  rw [fromAddr,Nat.add_assoc (divisionSpace (X.N x)+1),Nat.add_assoc]
  apply Contains.same s x hx
  change (World.join (prep.pack (X.N x)) (words (X.N x)))[1+(_+i)]? = some z
  rw [Nat.add_comm 1,World.join,List.getElem?_cons_succ,List.getElem?_append_right
    (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact hi

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
