import FastRegQuery
import FastRegWidth

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed
open Regular (natZ)
open TransferWidth (Scalar Fr)
open CyclicRow.Width (Small)
variable {L n N a b D E : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}

def Bounded (L : ℕ) (z : VecZ) := Scalar L z.1 ∧ Scalar L z.2

theorem scalarNat {x : ℕ} (h : x ≤ 2^L) : Scalar L (x:ℤ) := (fitsNat h).frac.re

theorem absNat {x : ℤ} (h : Scalar L x) : x.natAbs ≤ 2^L := by
  rw [Scalar, Small, ← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem Bounded.up {z : VecZ} (h : Bounded D z) (le : D ≤ E) : Bounded E z :=
  ⟨h.1.up le,h.2.up le⟩

theorem Bounded.mag {z : VecZ} (h : Bounded L z) :
    (Series.vector z).bound ≤ 2^(L+1) := by
  change z.1.natAbs + z.2.natAbs ≤ _
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (absNat h.1) (absNat h.2)

theorem Bounded.times {z t : VecZ} (hz : Bounded D z) (ht : Bounded E t) :
    Bounded (D+E+1) (Fixed.times z t) :=
  ⟨(hz.1.prod ht.1).diff (hz.2.prod ht.2), (hz.1.prod ht.2).sum (hz.2.prod ht.1)⟩

theorem sumBound {l : List VecZ} (h : ∀ z ∈ l, Bounded D z) :
    Bounded (D+l.length) l.sum := by
  induction l with
  | nil =>
    have hh : Scalar (D+0) 0 := (fitsNat (Nat.zero_le _)).frac.im
    exact ⟨hh,hh⟩
  | cons z zs ih =>
    have hz := (h z List.mem_cons_self).up (Nat.le_add_right D zs.length)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.sum_cons, List.length_cons, ← Nat.add_assoc]
    exact ⟨hz.1.sum ht.1,hz.2.sum ht.2⟩

theorem ratioBound {z : VecZ} {m : ℕ} (h : Bounded D z) (hp : 0 < m)
    (hu : m ≤ 2^E) (hb : b + E ≤ D) : Fr D (Transfer.ratio b m z) := by
  have hh : Scalar b ((2:ℤ)^b) := by rw [Scalar,Small,abs_of_nonneg (by positivity)]
  exact ⟨h.1,h.2,(hh.prod (scalarNat hu)).up hb,by change (0:ℤ) < 2^b*m; positivity⟩

theorem component (hn : n ≤ L) (ha : a ≤ L) (hb : b ≤ L)
    (hv : ∀ i, Bounded L (v i)) (hu : ∀ i : Fin n, Bounded L u[i]) (j : Fin n) :
    Fits (3*L+1) (Regular.componentZ n a b v u j) := by
  have hd : Bounded (L+L+1+n) (Interp.dot n v (Interp.table n u j)) := by
    unfold Interp.dot
    have hh := @sumBound (L+L+1) (List.ofFn fun i : Fin n => times (v i) (Interp.table n u j i))
    rw [List.length_ofFn] at hh
    apply hh
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (hv i).times (hu ⟨(i.val*j.val)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  have hc : n ≤ 2^L := hn.trans Nat.lt_two_pow_self.le
  refine ⟨ratioBound (hd.up (by omega)) (Nat.zero_lt_of_lt j.isLt) hc (by omega),?_⟩
  change Interp.mass n v ≤ _
  unfold Interp.mass
  refine (List.sum_le_length_nsmul _ (2^(L+1)) ?_).trans ?_
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (hv i).mag
  rw [List.length_ofFn]
  change n * 2^(L+1) ≤ _
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def inputWidth (n L : ℕ) := (n+16)*(L+4)

theorem coefficient (hn : n ≤ L) (ha : a ≤ L) (hb : b ≤ L) (hr : Short.radius N ≤ 2^L)
    (hv : ∀ i, Bounded L (v i)) (hu : ∀ i : Fin n, Bounded L u[i]) (j : Fin n) :
    Fits (inputWidth n L) (Regular.coefficient n N a b v u j) := by
  have hh : 16*Short.radius N ≤ 2^(L+4) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right _ hr
  have hx : (16*Short.radius N)^j.val ≤ 2^((L+4)*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hh _).trans (Nat.pow_le_pow_right (by positivity) j.isLt.le)
  refine (opFits .product (component hn ha hb hv hu j) (fitsNat hx)).up ?_
  unfold inputWidth
  rw [Nat.add_mul n 16, Nat.mul_comm n]
  omega

#print axioms component
#print axioms coefficient
end Rectangles.Analysis.Digits.Fast.RegularCount
