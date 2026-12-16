import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Pi.Units
import UnitConvolution
namespace Rectangles.Analysis.Digits.Fast.CRT
open Poles
open scoped Function
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- res:transform, main.tex 1930-1948. The list is computed from e alone.
def bases (e : ℕ) := e.primeFactorsList.dedup
abbrev power (e p : ℕ) := p ^ e.factorization p
def moduli (e : ℕ) := (bases e).map (power e)
abbrev Index (e : ℕ) := {p // p ∈ bases e}
abbrev Components (e : ℕ) := (p : Index e) → ZMod (power e p.val)
abbrev Coordinates (e : ℕ) := (p : Index e) → U (power e p.val)
variable {e p : ℕ}

theorem memBase : p ∈ bases e ↔ p ∈ e.primeFactors := by
  simp only [bases, Nat.primeFactors, List.mem_toFinset, List.mem_dedup]

theorem primePower (hp : p ∈ bases e) :
    Nat.Prime p ∧ 0 < e.factorization p ∧ power e p ∣ e := by
  have hm := memBase.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hm,
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ e.factorization.support from hm)),
    Nat.ordProj_dvd e p⟩

theorem product (he : 0 < e) : (moduli e).prod = e := by
  have hs : (bases e).toFinset = e.primeFactors := by ext; simp only [List.mem_toFinset,memBase]
  rw [moduli, ← List.prod_toFinset (power e) (show (bases e).Nodup from List.nodup_dedup _), hs]
  exact Nat.prod_factorization_pow_eq_self he.ne'

theorem coprime (e : ℕ) : (bases e).Pairwise (Nat.Coprime on power e) := by
  apply (List.nodup_dedup _).pairwise_of_forall_ne
  intro i hi j hj hij
  exact Nat.coprime_pow_primes _ _ (primePower hi).1 (primePower hj).1 hij

def project (x : ZMod e) : Components e := fun i =>
  ZMod.castHom (Nat.ordProj_dvd e i.val) (ZMod (power e i.val)) x

def residues (v : Components e) (p : ℕ) :=
  if h : p ∈ bases e then (v ⟨p,h⟩).val else 0

def recover (v : Components e) : ZMod e :=
  ((Nat.chineseRemainderOfList (residues v) (power e) (bases e) (coprime e)).val : ZMod e)

theorem projectNat (x : ℕ) (i : Index e) :
    project (x : ZMod e) i = (x : ZMod (power e i.val)) := by
  exact map_natCast (ZMod.castHom (Nat.ordProj_dvd e i.val) (ZMod (power e i.val))) x

theorem recoverProject (he : 0 < e) (x : ZMod e) : recover (project x) = x := by
  let : NeZero e := ⟨he.ne'⟩
  rw [← ZMod.natCast_zmod_val x]
  unfold recover
  rw [ZMod.natCast_eq_natCast_iff]
  let a := residues (project (x.val : ZMod e))
  have h : ∀ p ∈ bases e, x.val ≡ a p [MOD power e p] := by
    intro p hp
    simp only [a,residues,dite_eq_left hp,projectNat,ZMod.val_natCast]
    exact (Nat.mod_modEq _ _).symm
  have hh := Nat.chineseRemainderOfList_modEq_unique a (power e) (bases e) (coprime e) h
  rw [show ((bases e).map (power e)).prod = e from product he] at hh
  exact hh.symm

theorem projectRecover (v : Components e) : project (recover v) = v := by
  funext i
  have hp := (primePower i.property).1.pos
  let : NeZero (power e i.val) := ⟨pow_ne_zero _ hp.ne'⟩
  unfold recover
  rw [projectNat]
  have h := (Nat.chineseRemainderOfList (residues v) (power e) (bases e) (coprime e)).property
    i.val i.property
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  simp only [residues,dite_eq_left i.property,ZMod.natCast_zmod_val]

def rings (he : 0 < e) : ZMod e ≃+* Components e where
  toFun := project
  invFun := recover
  left_inv := recoverProject he
  right_inv := projectRecover
  map_mul' x y := funext fun i => map_mul (ZMod.castHom (Nat.ordProj_dvd e i.val)
    (ZMod (power e i.val))) x y
  map_add' x y := funext fun i => map_add (ZMod.castHom (Nat.ordProj_dvd e i.val)
    (ZMod (power e i.val))) x y

def encode (he : 0 < e) : U e ≃* Coordinates e :=
  (Units.mapEquiv (rings he).toMulEquiv).trans MulEquiv.piUnits

theorem difference (he : 0 < e) (h u : U e) (i : Index e) :
    encode he (h⁻¹*u) i = (encode he h i)⁻¹ * encode he u i := by
  rw [map_mul,map_inv]
  rfl

theorem projection (he : 0 < e) (u : U e) (i : Index e) :
    encode he u i = restrictUnit (power e i.val) u := by
  let : NeZero e := ⟨he.ne'⟩
  have hc := (valCoprime u).of_dvd_right (primePower i.property).2.2
  apply Units.ext
  change project (u : ZMod e) i = _
  rw [restrictUnit,dite_eq_left hc,ZMod.coe_unitOfCoprime]
  exact ZMod.cast_eq_val _

theorem onProduct (he : 0 < e) (X Y : U e → ℂ) (u : U e) :
    convolve X Y u =
      ∑ v ∈ (units e).map (encode he).toEquiv.toEmbedding,
        X ((encode he).symm v) * Y ((encode he).symm (v⁻¹ * encode he u)) := by
  rw [Finset.sum_map, convolve]
  apply Finset.sum_congr rfl
  intro i _
  change X i * Y (i⁻¹ * u) =
    X ((encode he).symm (encode he i)) * Y ((encode he).symm ((encode he i)⁻¹ * encode he u))
  rw [← map_inv,← map_mul,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

end Rectangles.Analysis.Digits.Fast.CRT
