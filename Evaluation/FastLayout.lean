import FastPair
namespace Rectangles.Analysis.Digits.Fast.Machine
open Poles Blue
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {e : ℕ}

structure Layout (e : ℕ) where
  sign : U e
  base : U e
  n : ℕ
  table : Array (Bool × ℕ)

def point (t : Layout e) (p : Bool × ℕ) := coord t.sign t.base p.1 p.2
def slot (t : Layout e) (u : U e) := t.table.getD (u : ZMod e).val (false,t.n)
def grid (n : ℕ) := [false,true].flatMap fun r => (List.range n).map fun i => (r,i)
def makeLayout (n : ℕ) (s a : U e) : Layout e :=
  let v := (grid n).foldl (fun z p =>
    z.setIfInBounds ((coord s a p.1 p.2 : U e) : ZMod e).val p) (Array.replicate e (false,n))
  ⟨s,a,n,v⟩

def goodLayout (t : Layout e) :=
  decide (t.base^t.n = 1 ∧ t.sign*t.sign = 1) &&
  (grid t.n).all (fun p => decide (slot t (point t p) = p)) &&
  (unitList e).all (fun u => decide ((slot t u).2 < t.n ∧ point t (slot t u) = u))

def selectLayout (e : ℕ) : Option (Layout e) :=
  let l := unitList e
  let n := l.length / 2
  let signs := l.filter fun s => decide (s ≠ 1 ∧ s*s = 1)
  let bases := l.filter fun a => decide (a^n = 1)
  (signs.product bases).findSome? (fun p =>
    let t := makeLayout n p.1 p.2
    if goodLayout t then some t else none)

structure LayoutOK (t : Layout e) : Prop where
  chart : PairChart e t.n t.sign t.base
  right : ∀ u : U e, (slot t u).2 < t.n ∧ point t (slot t u) = u

theorem gridMem {n : ℕ} (p : Bool × ℕ) : p ∈ grid n ↔ p ∈ domain n := by
  obtain ⟨r,k⟩ := p
  cases r <;> simp [grid,domain]

theorem layoutOK (he : 0 < e) {t : Layout e} (h : goodLayout t = true) : LayoutOK t := by
  simp only [goodLayout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hp,hs⟩,hl⟩,hr⟩ := h
  have hh (u : U e) := hr u (unitAll he u)
  refine ⟨⟨hp,hs,?_,?_⟩,hh⟩
  · intro p h₁ q h₂ heq
    exact (hl p ((gridMem p).mpr h₁)).symm.trans
      ((congrArg (slot t) heq).trans (hl q ((gridMem q).mpr h₂)))
  · intro u _
    exact ⟨slot t u,Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (hh u).1⟩,(hh u).2⟩

theorem selectedOK (he : 0 < e) {t : Layout e} (h : selectLayout e = some t) : LayoutOK t := by
  unfold selectLayout at h
  dsimp only at h
  generalize List.product _ _ = l at h
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [List.findSome?_cons] at h
    by_cases hc : goodLayout (makeLayout ((unitList e).length/2) p.1 p.2) = true
    · simp [hc] at h
      subst t
      exact layoutOK he hc
    · apply ih
      simpa [hc] using h

end Rectangles.Analysis.Digits.Fast.Machine
