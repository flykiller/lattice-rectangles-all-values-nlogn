import FastReadChart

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

namespace Codec
open Calc Line.Fixed

def tags : Tips → Bool × Bool × ℕ × ℕ × ℕ
  | .empty => (false,false,0,0,0)
  | .one a => (true,false,a,0,0)
  | .many a b c => (true,true,a,b,c)

def tips : Codec Tips :=
  (flag.pair (flag.pair (unsigned.pair (unsigned.pair unsigned)))).via tags

theorem tipsCases {t : α → Tips} (h : tips.view W t) :
    ∃ (live row : α → Bool) (a b c : α → ℕ),
      (∀ x, t x = if live x then (if row x then Tips.many (a x) (b x) (c x)
        else Tips.one (a x)) else Tips.empty) ∧ Flag W.env live ∧ Flag W.env row ∧
        Num W.env a ∧ Num W.env b ∧ Num W.env c := by
  refine ⟨fun x ↦ (tags (t x)).1,fun x ↦ (tags (t x)).2.1,fun x ↦ (tags (t x)).2.2.1,
    fun x ↦ (tags (t x)).2.2.2.1,fun x ↦ (tags (t x)).2.2.2.2,?_,h⟩
  intro x
  have ht : ∀ v : Tips, v = if (tags v).1 then
      (if (tags v).2.1 then Tips.many (tags v).2.2.1 (tags v).2.2.2.1 (tags v).2.2.2.2
        else Tips.one (tags v).2.2.1) else Tips.empty := by
    intro v
    cases v <;> rfl
  exact ht _

def leaf : Codec Leaf :=
  ((tips.array .empty).pair ((vecList.pair vecList).plane (#[],#[]))).via
    (fun v ↦ (v.tips,v.cells))

def blank : Leaf := ⟨#[],#[]⟩

def cache : Codec Cache := (leaf.array blank).plane #[]

theorem sliceData {v : α → Leaf} (h : leaf.view W v) (i : Num W.env n) (k : ℕ) :
    let a := fun x ↦ (Level.slice (v x) (n x) k).data
    tips.view W (fun x ↦ (a x).tips) ∧ SliceData W.env k a := by
  intro a
  refine ⟨atIndex (d:=tips) (e:=.empty) h.1 i .empty,?_⟩
  intro d hd j hj
  have t := two (d:=vecList.pair vecList) (a:=(#[],#[])) (T:=fun x ↦ (v x).cells)
    h.2 (Num.const d) (Num.const j) (#[],#[])
  have l : vecList.view W (fun x ↦ (fetchPair (v x) d j).1) := t.1
  have r : vecList.view W (fun x ↦ (fetchPair (v x) d j).2) := t.2
  simp only [a,Level.itemEq _ _ hd (by omega : j < d+1)]
  exact ⟨atIndex (d:=vec) (e:=0) l i 0,atIndex (d:=vec) (e:=0) r i 0⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
