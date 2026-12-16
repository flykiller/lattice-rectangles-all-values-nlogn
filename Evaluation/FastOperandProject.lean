import FastOperandWidth
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

open CyclicRow.Width (Small VectorFits RoundRaw Products vector products rounding powSmall)
variable {L e : ℕ}

theorem scalarSum {S : Finset (Fin orders)} (f : Fin orders → ℤ)
    (h : ∀ i, Small e (f i)) : Small (orders+e) (∑ i ∈ S, f i) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_add]
  have hc : S.card ≤ 2^orders := (card_le_univ S).trans
    (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem dot {x y : Fin orders → VecZ} (hx : ∀ i, Fixed.fits L (x i))
    (hy : ∀ i, Fixed.fits L (y i)) :
    (∀ i, Products (L+L+1) (x i) (y i)) ∧
    ∀ S : Finset (Fin orders), VectorFits (orders+(L+L+1)) (∑ i ∈ S, Fixed.times (x i) (y i)) := by
  have hh (i) := products (vector (hx i) le_rfl) (vector (hy i) le_rfl) le_rfl
  refine ⟨hh,fun S => ⟨?_,?_⟩⟩
  · rw [Prod.fst_sum]
    exact scalarSum _ (fun i => (hh i).result.1)
  · rw [Prod.snd_sum]
    exact scalarSum _ (fun i => (hh i).result.2)

noncomputable def span (L : ℕ) := orders + 4*L + 1 + L*orders + 2
def Project (L N i k : ℕ) (p : Bool) (x : ℤ) :=
  let u := x*(if p then (i:ℤ) else 1)*(i:ℤ)^k*2^keepBits N
  let v := (2:ℤ)^(inputBits N+phaseBits N)*orders*(leafM N:ℤ)^k
  RoundRaw (span L) u v ∧ Small (span L)
    (projectZ (inputBits N+phaseBits N) (keepBits N) orders (leafM N) i k p x)

theorem project {x : ℤ} (hs : Sizes N L) (hi : i ≤ leafM N)
    (hk : k ≤ orders) (hx : Small (orders+(L+L+1)) x) (p : Bool) :
    Project L N i k p x := by
  have hl : leafM N ≤ 2^L := by
    have hc : Nat.clog 2 (leafM N) ≤ L := by
      have hh := hs.leaf
      unfold signedBits magBits at hh
      omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hc
  have pow {a : ℕ} (ha : a ≤ leafM N) : Small (L*orders) ((a:ℤ)^k) := by
    rw [CyclicRow.Width.Small,abs_of_nonneg (by positivity),pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left (ha.trans hl) k).trans (Nat.pow_le_pow_right (by positivity) hk)
  have hc : Small L (if p then (i:ℤ) else 1) := by
    split
    · rw [CyclicRow.Width.Small,abs_of_nonneg (by positivity)]; exact_mod_cast hi.trans hl
    · simpa only [CyclicRow.Width.Small,abs_one] using (one_le_pow₀ (n:=L) (by decide : (1:ℤ) ≤ 2))
  have ho : Small orders (orders:ℤ) := by
    rw [CyclicRow.Width.Small,abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self (n:=orders)).le
  have hu := ((hx.prod hc).prod (pow hi)).prod (powSmall (keepBits N))
  have hv := ((powSmall (inputBits N+phaseBits N)).prod ho).prod (pow le_rfl)
  have h1 := hs.phase
  have h2 := hs.leaf
  have h3 : inputBits N ≤ phaseBits N := Nat.le_add_right _ _
  unfold signedBits magBits at h2
  have hm : 0 < leafM N := (balanced N).pos
  have hn := Fixed.sizePos
  have hh := rounding (e:=span L-2)
    (hu.up (by unfold span; omega)) (hv.up (by unfold span; omega))
    (by positivity) (w:=span L) (by unfold span; omega)
  exact ⟨hh,hh.output⟩

def LeafArithmetic (L N : ℕ) :=
  ∀ (u : LeafKey) (i : ℕ), i ≤ leafM N → ¬poleDigit N u i →
    ∀ (w p : Bool) (d : ℕ), d < orders → ∀ j,
    let x := fun a : Fin orders => LeafBank.values N w u i a.val
    let y := LeafBank.readPhase orders (LeafBank.phases orders (phaseBits N)) d
    let v := Fixed.dotZ x y
    (∀ a, Products (L+L+1) (x a) (y a)) ∧
    (∀ S : Finset (Fin orders), VectorFits (orders+(L+L+1)) (∑ a ∈ S, Fixed.times (x a) (y a))) ∧
    Project L N i (d-j) p v.1 ∧ Project L N i (d-j) p v.2

theorem leafArithmetic (hn : 2^32 ≤ N) (hs : Sizes N L) : LeafArithmetic L N := by
  intro u i hi hf w p d hd j x y v
  obtain ⟨h1,h2⟩ := dot (x:=x) (y:=y)
    (fun a => enlarge (inputFits hn u w hf a) hs.phase)
    (fun a => enlarge (phaseFits N d a) hs.phase)
  have hv : VectorFits (orders+(L+L+1)) v := h2 univ
  exact ⟨h1,h2,project hs hi (by omega) hv.1 p,project hs hi (by omega) hv.2 p⟩

