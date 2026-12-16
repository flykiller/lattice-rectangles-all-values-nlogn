import Scatter

namespace Rectangles.Analysis.Digits
open Finset Poles Spread

def residues (d : ℕ) := (List.range d).filter (fun i => Nat.Coprime i d)

def asUnit (d : ℕ) (v : {i // i ∈ residues d}) : U d :=
  ZMod.unitOfCoprime v.val (of_decide_eq_true (List.mem_filter.mp v.property).2)

def unitList (d : ℕ) := (residues d).attach.map (asUnit d)
def sources (N : ℕ) : List Source :=
  ((List.range (4*N.sqrt)).filter (fun d => 1 ≤ d)).sigma unitList

theorem unitValue (d : ℕ) (v : {i // i ∈ residues d}) : val (asUnit d v) = v.val :=
  valUnit _ (List.mem_range.mp (List.mem_filter.mp v.property).1)

theorem unitNodup (d : ℕ) : (unitList d).Nodup := by
  have hn : (residues d).Nodup := List.nodup_range.filter _
  apply hn.attach.map
  intro i j h
  exact Subtype.ext (by rw [← unitValue d i,← unitValue d j,h])

theorem unitAll {d : ℕ} (hd : 0 < d) (u : U d) : u ∈ unitList d := by
  have h : val u ∈ residues d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (valBound hd u),decide_eq_true (valCoprime u)⟩
  let v : {i // i ∈ residues d} := ⟨val u,h⟩
  exact List.mem_map.mpr ⟨v,List.mem_attach _ _,valInj hd (unitValue d v)⟩

theorem sourcesNodup (N : ℕ) : (sources N).Nodup :=
  (List.nodup_range.filter _).sigma unitNodup

open scoped Classical
theorem sourcesEq (N : ℕ) : (sources N).toFinset = Spread.sources N := by
  ext s
  rw [List.mem_toFinset,Digits.sources,List.mem_sigma,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Spread.sources,mem_sigma,mem_Ico]
  exact ⟨fun h => ⟨⟨h.1.2,h.1.1⟩,memUnits h.1.2 _⟩,
    fun h => ⟨⟨h.1.2,h.1.1⟩,unitAll h.1.1 _⟩⟩

end Rectangles.Analysis.Digits
