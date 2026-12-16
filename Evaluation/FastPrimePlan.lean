import FastOdd
namespace Rectangles.Analysis.Digits.Fast.Machine
open Poles Blue Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {e n p : ℕ}

def cycleTable (n : ℕ) (a : U e) : Chart e :=
  let v := (List.range n).foldl (fun z i => z.setIfInBounds (val (a^i)) i)
    (Array.replicate e n)
  ⟨a,n,v⟩

theorem cycleTableOK (he : 0 < e) {a : U e} (h : Cycle e n a) : Valid (cycleTable n a) := by
  refine ⟨h,fun u => ?_⟩
  obtain ⟨i,hi,hu⟩ := h.full u (memUnits he u)
  subst u
  have inv : address (cycleTable n a) (a^i) = i := by
    apply inverseRead (fun j => val (a^j)) i n (List.range n) (Array.replicate e n)
    · rw [Array.size_replicate]
      exact valBound he _
    · exact fun j hj eq => h.unique (mem_range.mpr (List.mem_range.mp hj))
        (mem_range.mpr hi) (valInj he eq)
    · exact Or.inl (List.mem_range.mpr hi)
  rw [inv]
  exact ⟨hi,rfl⟩

theorem fullOrder (he : 0 < e) {a : U e} (ho : orderOf a = e.totient) :
    Cycle e e.totient a := by
  let : NeZero e := ⟨he.ne'⟩
  have hi : Set.InjOn (fun i : ℕ => a^i) (↑(range e.totient)) := by
    intro i hi j hj
    rw [← ho] at hi hj
    exact pow_injOn_Iio_orderOf (x:=a) (mem_range.mp hi) (mem_range.mp hj)
  refine ⟨Nat.totient_pos.mpr he,ho ▸ pow_orderOf_eq_one a,hi,?_⟩
  have hs : (range e.totient).image (fun i => a^i) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr hi,card_range,card_univ,ZMod.card_units_eq_totient]
  intro u _
  obtain ⟨i,hi,hu⟩ := mem_image.mp (show u ∈ (range e.totient).image (fun i => a^i) by
    rw [hs]; exact mem_univ _)
  exact ⟨i,mem_range.mp hi,hu⟩

def oddStrategy (hp : p.Prime) (ho : Odd p) (k : ℕ) : Strategy (p^(k+1)) :=
  let a := OddAxis.generator p k
  let h := pow_pos hp.pos (k+1)
  .cycle (cycleTable _ a) (cycleTableOK h (fullOrder h (OddAxis.generatorOrder hp ho k)))

-- Single prime-power factors have a constructive plan. Multiple factors
-- currently retain the previous route until all Fourier axes are connected.
def planFor (e : ℕ) : Strategy e :=
  if he : 0 < e then
    match hs : CRT.bases e with
    | [p] =>
      if h : p = 2 then strategy e else
        let hp := CRT.primePower (show p ∈ CRT.bases e by rw [hs]; simp)
        have eq : p^(e.factorization p-1+1) = e := by
          rw [Nat.sub_add_cancel hp.2.1]
          have hh := CRT.product he
          simpa only [CRT.moduli,hs,List.map_singleton,List.prod_singleton] using hh
        eq ▸ oddStrategy hp.1 (hp.1.odd_of_ne_two h) (e.factorization p-1)
    | _ => strategy e
  else .direct

end Rectangles.Analysis.Digits.Fast.Machine
