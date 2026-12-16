import FastBinary
namespace Rectangles.Analysis.Digits.Fast.Machine
open Poles Blue
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {e n : ℕ}

-- Loading an injective list of keys leaves the right preimage at each used address.
theorem inverseRead {α : Type} (key : α → ℕ) (u defaultValue : α)
    (l : List α) (a : Array α) (hk : key u < a.size)
    (hi : ∀ v ∈ l, key v = key u → v = u)
    (hh : u ∈ l ∨ a.getD (key u) defaultValue = u) :
    (l.foldl (fun z v => z.setIfInBounds (key v) v) a).getD (key u) defaultValue = u := by
  induction l generalizing a with
  | nil => exact hh.resolve_left (by simp)
  | cons v l ih =>
    rw [List.foldl_cons]
    apply ih
    · simpa only [Array.size_setIfInBounds] using hk
    · exact fun x hx => hi x (List.mem_cons_of_mem _ hx)
    · by_cases hv : key v = key u
      · have he := hi v List.mem_cons_self hv
        subst v
        right
        simp [Array.getD_eq_getD_getElem?,hk]
      · rcases hh with hh | hh
        · exact Or.inl ((List.mem_cons.mp hh).resolve_left (fun h => hv (congrArg key h.symm)))
        · right
          simpa [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,hv] using hh

theorem makeOK (he : 0 < e) {s a : U e} (h : PairChart e n s a) :
    LayoutOK (makeLayout n s a) := by
  refine ⟨h,fun u => ?_⟩
  obtain ⟨p,hp,hu⟩ := h.full u (memUnits he u)
  subst u
  let f := fun q : Bool × ℕ => coord s a q.1 q.2
  have inv : slot (makeLayout n s a) (f p) = p := by
    apply inverseRead (fun q => val (f q)) p (false,n) (grid n) (Array.replicate e (false,n))
    · rw [Array.size_replicate]
      exact valBound he _
    · exact fun v hv eq => h.unique ((gridMem v).mp hv) hp (valInj he eq)
    · exact Or.inl ((gridMem p).mpr hp)
  change (slot (makeLayout n s a) (f p)).2 < n ∧
    point (makeLayout n s a) (slot (makeLayout n s a) (f p)) = f p
  rw [inv]
  exact ⟨Finset.mem_range.mp (Finset.mem_product.mp hp).2,rfl⟩

inductive Strategy (e : ℕ) where
  | cycle (t : Chart e) (h : Valid t)
  | pair (t : Layout e) (h : LayoutOK t)
  | direct

namespace BinaryAxis

def big (k : ℕ) : Strategy (modulus k) :=
  .pair (makeLayout (len k) (-1) (five k)) (makeOK (by unfold modulus; positivity) (chart k))

def two : Strategy 2 :=
  .cycle (candidate 1 1) (checked (by decide) (by decide))

def four : Strategy 4 :=
  .cycle (candidate 2 (-1)) (checked (by decide) (by decide))

end BinaryAxis

def general (e : ℕ) : Strategy e :=
  if he : 0 < e then
    match hc : choose e with
    | some t => .cycle t (chosenValid he hc)
    | none =>
      match hp : selectLayout e with
      | some t => .pair t (selectedOK he hp)
      | none => .direct
  else .direct

-- Direct construction for powers of two precedes any generator search.
def strategy (e : ℕ) : Strategy e :=
  if h : e = 2 then h.symm ▸ BinaryAxis.two
  else if h : e = 4 then h.symm ▸ BinaryAxis.four
  else
    let k := Nat.log 2 e - 3
    if h : e = BinaryAxis.modulus k then h.symm ▸ BinaryAxis.big k else general e

theorem binaryStrategy (k : ℕ) :
    strategy (BinaryAxis.modulus k) = BinaryAxis.big k := by
  have h : 8 ≤ BinaryAxis.modulus k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 ≤ k+3)
  have hl : Nat.log 2 (BinaryAxis.modulus k)-3 = k := by
    rw [BinaryAxis.modulus,Nat.log_pow (by decide)]; omega
  simp [strategy,show BinaryAxis.modulus k ≠ 2 by omega,show BinaryAxis.modulus k ≠ 4 by omega]
  have aux (i : ℕ) (hi : i = k) (hm : BinaryAxis.modulus k = BinaryAxis.modulus i) :
      (hm.symm ▸ BinaryAxis.big i : Strategy (BinaryAxis.modulus k)) = BinaryAxis.big k := by
    subst i
    rfl
  exact aux _ hl (congrArg BinaryAxis.modulus hl.symm)

end Rectangles.Analysis.Digits.Fast.Machine
