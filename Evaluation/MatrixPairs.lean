import MatrixNumbers

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev J := Fin 47

def radius (j : J) := radii[j.val]?.getD 0

def paired (j : J) (p : Bool) : Transfer.I :=
  if p then ⟨47+j.val, by omega⟩ else ⟨46-j.val, by omega⟩

def index : J × Bool ≃ Transfer.I where
  toFun z := paired z.1 z.2
  invFun i := if h : i.val < 47 then (⟨46-i.val, by omega⟩,false) else (⟨i.val-47, by omega⟩,true)
  left_inv := by
    rintro ⟨j,b⟩
    cases b <;> simp only [paired, ↓reduceIte, Bool.false_eq_true] <;> split
    all_goals first | omega | exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split <;> simp only [paired, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem unroll : List.ofFn radius = radii := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    rfl
  intro i hi hj
  rw [List.getElem_ofFn, radius, List.getElem?_eq_getElem hj]
  rfl

set_option maxHeartbeats 8000000 in
theorem symmetric (j : J) :
    node (paired j true) = (radius j:ℤ) ∧ node (paired j false) = -(radius j:ℤ) := by
  fin_cases j <;> decide +kernel

theorem positive (j : J) : 0 < radius j := by
  fin_cases j <;> decide +kernel

theorem injective : Function.Injective radius := by
  intro i j h
  have he : node (paired i true) = node (paired j true) := by rw [(symmetric i).1,(symmetric j).1,h]
  simp only [node,abscissaEq,sub_left_inj, Int.ofNat_inj] at he
  have hh : index (i,true) = index (j,true) := Far.Wide.sorted.injective he
  exact congrArg Prod.fst (index.injective hh)

theorem splitProd {α : Type} [CommMonoid α] (f : Transfer.I → α) :
    ∏ i, f i = ∏ j : J, f (paired j true) * f (paired j false) := by
  rw [← index.prod_comp f, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,index, Equiv.coe_fn_mk]

theorem splitSum {α : Type} [AddCommMonoid α] (f : Transfer.I → α) :
    ∑ i, f i = ∑ j : J, (f (paired j true) + f (paired j false)) := by
  rw [← index.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,index, Equiv.coe_fn_mk]
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
