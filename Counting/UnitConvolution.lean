import Unity
import Mathlib.Data.ZMod.Basic
noncomputable section
namespace Rectangles.Analysis.Poles
open Finset
open scoped Classical

abbrev U (e : ℕ) := (ZMod e)ˣ
def units (e : ℕ) : Finset (U e) :=
  if h : 0 < e then by letI : NeZero e := ⟨h.ne'⟩; exact univ else ∅
def val {e : ℕ} (u : U e) := (u : ZMod e).val
def divisors (d : ℕ) := d.divisors.filter (fun e => 1 < e)
def reduced (d k : ℕ) := d / k.gcd d
def liftIndex (d : ℕ) {e : ℕ} (u : U e) := (d/e)*val u

theorem memUnits {e : ℕ} (he : 0 < e) (u : U e) : u ∈ units e := by
  let : NeZero e := ⟨he.ne'⟩
  simp [units,he]

theorem valBound {e : ℕ} (he : 0 < e) (u : U e) : val u < e := by
  let : NeZero e := ⟨he.ne'⟩
  exact ZMod.val_lt _

theorem valInj {e : ℕ} (he : 0 < e) : Function.Injective (@val e) := by
  let : NeZero e := ⟨he.ne'⟩
  exact fun _ _ h => Units.ext (ZMod.val_injective e h)

theorem valCoprime {e : ℕ} (u : U e) : Nat.Coprime (val u) e :=
  ZMod.val_coe_unit_coprime u

theorem valUnit {e k : ℕ} (hc : Nat.Coprime k e) (hk : k < e) :
    val (ZMod.unitOfCoprime k hc) = k := by
  rw [val,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hk]

theorem reducedMem {d k : ℕ} (h : k ∈ Ico 1 d) : reduced d k ∈ divisors d := by
  obtain ⟨hk,hd⟩ := mem_Ico.mp h
  have hp := Nat.gcd_pos_of_pos_left d hk
  have h0 : d ≠ 0 := by omega
  have hv := Nat.gcd_dvd_right k d
  have hm := Nat.div_mul_cancel hv
  have hs := Nat.le_of_dvd hk (Nat.gcd_dvd_left k d)
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,h0⟩,?_⟩
  by_contra e
  have he : d/k.gcd d ≤ 1 := Nat.le_of_not_gt e
  have hle := Nat.mul_le_mul_right (k.gcd d) he
  rw [hm,one_mul] at hle
  omega

theorem liftFacts {d e : ℕ} (he : e ∈ divisors d) (v : U e) :
    liftIndex d v ∈ Ico 1 d ∧ reduced d (liftIndex d v) = e := by
  obtain ⟨hmem,h1⟩ := mem_filter.mp he
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hmem
  have h2 : 0 < e := by omega
  have ht := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) h2
  have hc : Nat.gcd (val v) e = 1 := valCoprime v
  have hpos : 0 < val v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.gcd_zero_left] at hc
    omega
  have hx : Nat.gcd (liftIndex d v) d = d/e := by
    have hu := Nat.gcd_mul_left (d/e) (val v) e
    rw [Nat.div_mul_cancel hd,hc,mul_one] at hu
    exact hu
  refine ⟨mem_Ico.mpr ⟨Nat.mul_pos ht hpos,?_⟩,?_⟩
  · exact (Nat.mul_lt_mul_of_pos_left (valBound h2 v) ht).trans_eq (Nat.div_mul_cancel hd)
  · rw [reduced,hx,Nat.div_div_self hd h0]

theorem sumReduced {d : ℕ} (f : ℕ → ℂ) :
    (∑ k ∈ Ico 1 d, f k) =
      ∑ e ∈ divisors d, ∑ v ∈ units e, f (liftIndex d v) := by
  rw [← sum_fiberwise_of_maps_to (g := reduced d) (fun _ h => reducedMem h) f]
  apply sum_congr rfl
  intro e he
  obtain ⟨hmem,h1⟩ := mem_filter.mp he
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hmem
  have h2 : 0 < e := by omega
  have ht := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) h2
  symm
  refine sum_bij (fun v _ => liftIndex d v) (fun v _ => mem_filter.mpr (liftFacts he v))
    (fun _ _ _ _ h => valInj h2 (Nat.eq_of_mul_eq_mul_left ht h)) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨h,hr⟩ := mem_filter.mp hk
  obtain ⟨hk1,hkd⟩ := mem_Ico.mp h
  have hg := Nat.gcd_pos_of_pos_left d hk1
  have hf : d/e = Nat.gcd k d := by
    rw [← hr,reduced,Nat.div_div_self (Nat.gcd_dvd_right _ _) h0]
  have hc : Nat.Coprime (k/k.gcd d) e := by
    rw [← hr]; exact Nat.coprime_div_gcd_div_gcd hg
  have hv : k/k.gcd d < e := by
    rw [Nat.div_lt_iff_lt_mul hg,← hf,Nat.mul_div_cancel' hd]
    exact hkd
  refine ⟨ZMod.unitOfCoprime _ hc,memUnits h2 _,?_⟩
  rw [liftIndex,valUnit hc hv,hf,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

def restrictUnit (e : ℕ) {d : ℕ} (u : U d) : U e :=
  if h : Nat.Coprime (val u) e then ZMod.unitOfCoprime (val u) h else 1

def primitivePhase {e : ℕ} (u : U e) := root e ^ val u

theorem rootReduce {d e : ℕ} (hd : 0 < d) (he : e ∣ d) :
    root d ^ (d/e) = root e := by
  have h1 := Nat.pos_of_dvd_of_pos he hd
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hh : ((d/e : ℕ) : ℂ)*e = d := by exact_mod_cast Nat.div_mul_cancel he
  rw [root,root,← Complex.exp_nat_mul]
  congr 1
  field_simp
  ring_nf
  exact hh

theorem phaseReduce {d e : ℕ} (he : e ∈ divisors d) (u : U d) (v : U e) :
    primitivePhase u ^ liftIndex d v = primitivePhase (v * restrictUnit e u) := by
  obtain ⟨hmem,h1⟩ := mem_filter.mp he
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hmem
  have h2 : 0 < e := by omega
  have hc := Nat.Coprime.of_dvd_right hd (valCoprime u)
  have heq : val (v*restrictUnit e u) = (val v * val u) % e := by
    rw [restrictUnit,dite_eq_left hc]
    simp only [val,Units.val_mul,ZMod.coe_unitOfCoprime,
      ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]
  rw [primitivePhase,primitivePhase,heq,show ∀ k : ℕ, root e ^ (k % e) = root e ^ k by
      intro k; rw [show k%e = k%orderOf (root e) by rw [← (primitiveRoot h2).eq_orderOf]]
      exact pow_mod_orderOf _ _,liftIndex,← pow_mul,
    show val u * (d/e*val v) = d/e*(val v*val u) by ring,pow_mul,rootReduce (Nat.pos_of_ne_zero h0) hd]

def convolve {e : ℕ} (X Y : U e → ℂ) (u : U e) :=
  ∑ h ∈ units e, X h * Y (h⁻¹*u)

def block (d e : ℕ) (W : ℕ → ℂ) (V : ℂ → ℂ) (u : U d) :=
  convolve (fun h : U e => W (liftIndex d h⁻¹)) (fun v => V (primitivePhase v)) (restrictUnit e u)

theorem unitConvolution {d : ℕ} (W : ℕ → ℂ) (V : ℂ → ℂ) (u : U d) :
    (∑ k ∈ Ico 1 d, W k * V (primitivePhase u ^ k)) =
      ∑ e ∈ divisors d, block d e W V u := by
  rw [sumReduced]
  apply sum_congr rfl
  intro e he
  have h1 := (mem_filter.mp he).2
  have hp : 0 < e := by omega
  unfold block convolve
  refine sum_bij' (fun v _ => v⁻¹) (fun v _ => v⁻¹)
    (fun _ _ => memUnits hp _) (fun _ _ => memUnits hp _) (fun v _ => inv_inv v)
    (fun v _ => inv_inv v) ?_
  intro v _
  simp only [inv_inv,phaseReduce he]

#print axioms unitConvolution
end Rectangles.Analysis.Poles
