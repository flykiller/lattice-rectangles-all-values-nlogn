import FastAxis
namespace Rectangles.Analysis.Digits.Fast.Machine
open Poles Blue
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Chart (e : ℕ) where
  a : U e
  n : ℕ
  inverse : Array ℕ

variable {e : ℕ}

def address (t : Chart e) (u : U e) := t.inverse.getD (u : ZMod e).val t.n

def candidate (n : ℕ) (a : U e) : Chart e :=
  let v := n.fold (fun i _ z => z.setIfInBounds ((a^i : U e) : ZMod e).val i)
    (Array.replicate e n)
  ⟨a,n,v⟩

def check (t : Chart e) : Bool :=
  decide (0 < t.n ∧ t.a^t.n = 1) &&
  (List.range t.n).all (fun i => decide (address t (t.a^i) = i)) &&
  (unitList e).all (fun u =>
    let k := address t u
    decide (k < t.n ∧ t.a^k = u))

def choose (e : ℕ) : Option (Chart e) :=
  let l := unitList e
  l.findSome? (fun a =>
    let t := candidate l.length a
    if check t then some t else none)

structure Valid (t : Chart e) : Prop where
  cycle : Cycle e t.n t.a
  right : ∀ u : U e, address t u < t.n ∧ t.a^(address t u) = u

theorem checked (he : 0 < e) {t : Chart e} (h : check t = true) : Valid t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hn,hp⟩,hl⟩,hr⟩ := h
  have hh (u : U e) := hr u (unitAll he u)
  refine ⟨⟨hn,hp,?_,?_⟩,hh⟩
  · intro i hi j hj hij
    exact (hl i (Finset.mem_range.mp hi)).symm.trans
      ((congrArg (address t) hij).trans (hl j (Finset.mem_range.mp hj)))
  · intro u _
    exact ⟨address t u,hh u⟩

theorem chosenValid (he : 0 < e) {t : Chart e} (h : choose e = some t) : Valid t := by
  unfold choose at h
  dsimp only at h
  generalize unitList e = l at h
  generalize l.length = n at h
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.findSome?_cons] at h
    by_cases hc : check (candidate n a) = true
    · simp [hc] at h
      subst t
      exact checked he hc
    · apply ih
      simpa [hc] using h

end Rectangles.Analysis.Digits.Fast.Machine
