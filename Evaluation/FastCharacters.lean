import FastTables
namespace Rectangles.Analysis.Digits.Fast.Machine.Mixed
open Poles Blue Tensor
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
variable {e p n : ℕ}

-- Algebraic condition needed in addition to the indexing bijection.
def Law {G : Type} [Mul G] (r : Radices G) : Prop :=
  ∀ (u v : G) (k : Ix r.shape), chi r.shape (r.code (u*v)) k =
    chi r.shape (r.code u) k * chi r.shape (r.code v) k

def plus (i j : Fin n) : Fin n :=
  ⟨(i.val+j.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem powPlus {G : Type} [Monoid G] {a : G} (h : a^n = 1) (i j : Fin n) :
    a^(plus i j).val = a^i.val * a^j.val := by
  rw [← pow_add]
  conv_rhs => arg 2; rw [← Nat.mod_add_div (i.val+j.val) n]
  rw [pow_add,pow_mul,h,one_pow,mul_one]
  rfl

theorem digit (i j k : Fin n) : chi (.axis n) (plus i j) k =
    chi (.axis n) i k * chi (.axis n) j k := by
  have hn := Nat.zero_lt_of_lt i.isLt
  simp only [chi]
  apply powPlus
  change ((Tensor.wave n)^k.val)^n = 1
  rw [← pow_mul,mul_comm,pow_mul,(Tensor.primitive hn).pow_eq_one,one_pow]

theorem oneLaw (t : Chart e) (h : Valid t) : Law (oneAxis t h) := by
  intro u v k
  let c := cyclicCode t h
  have eq : c (u*v) = plus (c u) (c v) := by
    apply c.symm.injective
    rw [Equiv.symm_apply_apply]
    change u*v = t.a^(plus (c u) (c v)).val
    rw [powPlus h.cycle.period]
    exact congrArg₂ (· * ·) (h.right u).2.symm (h.right v).2.symm
  change chi (.axis t.n) (c (u*v)) k = _
  rw [eq]
  exact digit (c u) (c v) k

theorem signPow (s : U e) (r : Fin 2) :
    (if finTwoEquiv r then s else 1) = s^r.val := by
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · change (1 : U e) = s^0
    rw [pow_zero]
  · change s = s^1
    rw [pow_one]

theorem pairLaw (t : Layout e) (h : LayoutOK t) : Law (twoAxes t h) := by
  intro u v k
  let c : U e ≃ Fin 2 × Fin t.n := (pairCode t h).trans
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _))
  have decode (z : Fin 2 × Fin t.n) : c.symm z = t.sign^z.1.val * t.base^z.2.val := by
    change (if finTwoEquiv z.1 then t.sign else 1)*t.base^z.2.val = _
    rw [signPow]
  have eq : c (u*v) = (plus (c u).1 (c v).1,plus (c u).2 (c v).2) := by
    apply c.symm.injective
    rw [Equiv.symm_apply_apply,decode,powPlus (show t.sign^2 = 1 by rw [pow_two,h.chart.sign]),
      powPlus h.chart.period,mul_mul_mul_comm,← decode (c u),← decode (c v),
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  let a := Shape.axis 2
  let b := Shape.axis t.n
  obtain ⟨z,hz⟩ := (Tensor.join (a:=a) (b:=b)).surjective k
  subst k
  change chi (.both a b) (Tensor.join (c (u*v))) (Tensor.join z) =
    chi (.both a b) (Tensor.join (c u)) (Tensor.join z) *
    chi (.both a b) (Tensor.join (c v)) (Tensor.join z)
  rw [eq]
  erw [chiJoin (a:=a) (b:=b),chiJoin (a:=a) (b:=b),chiJoin (a:=a) (b:=b)]
  exact (congrArg₂ (· * ·) (digit _ _ z.1) (digit _ _ z.2)).trans (mul_mul_mul_comm _ _ _ _)

theorem binaryLaw (k : ℕ) : Law (binary k) := by
  match k with
  | 0 => exact oneLaw _ _
  | 1 => exact oneLaw _ _
  | k+2 => exact pairLaw _ _

theorem primeLaw (hp : p.Prime) (k : ℕ) : Law (primeAxes hp k) := by
  by_cases hh : p = 2
  · subst p
    rw [primeAxes,dite_eq_left (rfl : (2:ℕ) = 2)]
    exact binaryLaw k
  · rw [primeAxes,dite_eq_right hh]
    exact oneLaw _ _

theorem factorLaw (e p : ℕ) (h : p ∈ CRT.bases e) : Law (factor e p h) := by
  have aux {a b : ℕ} (he : a = b) (r : Radices (U (p^a))) (hr : Law r) :
      Law (Eq.mp (congrArg (fun k => Radices (U (p^k))) he) r) := by
    subst b; exact hr
  exact aux (Nat.sub_add_cancel (CRT.primePower h).2.1) _ (primeLaw (CRT.primePower h).1 _)

theorem togetherLaw (e : ℕ) (l : List ℕ) (hn : l.Nodup) (hs : ∀ p ∈ l, p ∈ CRT.bases e) :
    Law (together e l hn hs) := by
  induction l with
  | nil => intro u v k; exact (one_mul (1:ℂ)).symm
  | cons p l ih =>
    let a := factor e p (hs p List.mem_cons_self)
    let h₁ := (List.nodup_cons.mp hn).1
    let h₂ := (List.nodup_cons.mp hn).2
    let h₃ := fun q (hq : q ∈ l) => hs q (List.mem_cons_of_mem _ hq)
    let b := together e l h₂ h₃
    let c := headTail e p l h₁
    let d := Equiv.prodCongr a.code b.code
    intro u v k
    obtain ⟨z,hz⟩ := (Tensor.join (a:=a.shape) (b:=b.shape)).surjective k
    subst k
    change chi (.both a.shape b.shape) (Tensor.join (d (c (u*v)))) (Tensor.join z) =
      chi (.both a.shape b.shape) (Tensor.join (d (c u))) (Tensor.join z) *
      chi (.both a.shape b.shape) (Tensor.join (d (c v))) (Tensor.join z)
    rw [chiJoin,chiJoin,chiJoin]
    exact (congrArg₂ (· * ·) (factorLaw e p (hs p List.mem_cons_self) (c u).1 (c v).1 z.1)
      (ih h₂ h₃ (c u).2 (c v).2 z.2)).trans (mul_mul_mul_comm _ _ _ _)

theorem radixLaw (he : 0 < e) : Law (radix he) := by
  intro u v k
  let r := together e (CRT.bases e) (List.nodup_dedup _) (fun _ h => h)
  change chi r.shape (r.code (CRT.encode he (u*v))) k = _
  rw [map_mul]
  exact togetherLaw e _ _ _ (CRT.encode he u) (CRT.encode he v) k

end
end Rectangles.Analysis.Digits.Fast.Machine.Mixed
