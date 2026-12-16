import RoundBasic
import FastSeedInteger
import RoundResult

namespace Rectangles.Analysis.Line.ZTransform
open Fixed
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- D is the common fixed-point denominator. The product has denominator D².
def mac (D : ℤ) (u t v : VecZ) : VecZ :=
  let p := times t v
  (D*u.1+p.1,D*u.2+p.2)


def load (t : Array VecZ) (i : ℕ) := t.getD i (0,0)
def phase (L : ℕ) (t : Array VecZ) (i : ℕ) := load t (i%L)

structure Buffer where
  data : Array VecZ
  loads : ℕ
  outputs : ℕ
  peak : ℕ

-- Evaluate the even child first. Its result stays live during the odd child.
def build (D : ℤ) (L : ℕ) (t x : Array VecZ) : ℕ → ℕ → ℕ → Buffer
  | 0, a, _ => ⟨#[load x a],1,0,1⟩
  | d+1, a, s =>
    let l := build D L t x d a (s*2)
    let r := build D L t x d (a+s) (s*2)
    let m := l.data.size
    let y := Array.ofFn fun i : Fin (m*2) =>
      let k := i.val % m
      shrink D (mac D (load l.data k) (phase L t (s*i.val)) (load r.data k))
    ⟨y,l.loads+r.loads,l.outputs+r.outputs+m*2,
      max l.peak (max (m+r.peak) (m+r.data.size+y.size))⟩

theorem charges (D : ℤ) (L : ℕ) (t x : Array VecZ) (d a s : ℕ) :
    let b := build D L t x d a s
    b.data.size = 2^d ∧ b.loads = 2^d ∧ b.outputs = d*2^d ∧ b.peak ≤ 2*2^d := by
  induction d generalizing a s with
  | zero => simp [build]
  | succ d ih =>
    obtain ⟨l,u,v,p⟩ := ih a (s*2)
    obtain ⟨r,h,g,q⟩ := ih (a+s) (s*2)
    simp only [build,Array.size_ofFn,l,u,v,r,h,g,pow_succ,true_and]
    exact ⟨by omega,by ring,by omega⟩

theorem loadFn {m i : ℕ} (f : Fin m → VecZ) (hi : i < m) :
    load (Array.ofFn f) i = f ⟨i,hi⟩ := by
  simp [load,Array.getD_eq_getD_getElem?,hi]

noncomputable section

theorem macEq (B : ℕ) (u t v : VecZ) :
    unpack (B+B) (mac (2^B) u t v) = unpack B u + unpack B t * unpack B v := by
  rw [← timesEq]
  apply Complex.ext <;> simp [unpack,mac,pow_add] <;> field_simp

theorem butterflyEq (B : ℕ) (u t v : VecZ) :
    unpack B (shrink (2^B) (mac (2^B) u t v)) =
    quant B (unpack B u + unpack B t * unpack B v) := by
  rw [shrinkEq B B,macEq]; rfl

theorem rounding {a b c e w t : ℂ} {E : ℝ} (B : ℕ) (hw : ‖w‖ = 1)
    (ht : ‖t-w‖ ≤ stepSize B) (ha : ‖a-c‖ ≤ E) (hb : ‖b-e‖ ≤ E) :
    ‖quant B (a+t*b) - (c+w*e)‖ ≤ (2+stepSize B)*E + stepSize B*(‖e‖+1) :=
  Radix.perturbed B hw ht ha hb

open Radix in
theorem precisionError (B L : ℕ) (t x : Array VecZ) (d a s : ℕ) {z : ℂ} {A : ℝ} {u : ℕ → ℂ}
    (ha : 1 ≤ A) (hz : ‖z‖ = 1) (hp : z^(2^d) = 1)
    (ht : ∀ i, ‖unpack B (phase L t (s*i)) - z^i‖ ≤ stepSize B)
    (hx : ∀ i < 2^d, ‖u i‖ ≤ A)
    (hy : ∀ i < 2^d, ‖unpack B (load x (a+s*i)) - u i‖ ≤ 2*stepSize B)
    (k : ℕ) (hk : k < 2^d) :
    ‖unpack B (load (build (2^B) L t x d a s).data k) - dft d z u k‖ ≤
      Radix.growth B d * (A+1) * stepSize B := by
  have hu : 0 ≤ stepSize B := by unfold stepSize; positivity
  induction d generalizing a s z u k with
  | zero =>
    rw [show k = 0 by simpa using hk]
    simpa [build,load,dft,growthBase,Array.getD_eq_getD_getElem?] using
      (hy 0 (by simp)).trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ A+1) hu)
  | succ d ih =>
    have hz' : ‖z^2‖ = 1 := by simp [norm_pow,hz]
    have hp' : (z^2)^(2^d) = 1 := by rw [← pow_mul,mul_comm,← pow_succ,hp]
    have ht' (i : ℕ) : ‖unpack B (phase L t (s*2*i)) - (z^2)^i‖ ≤ stepSize B := by
      rw [mul_assoc,← pow_mul]; exact ht (2*i)
    have hmod := Nat.mod_lt k (by positivity : 0 < 2^d)
    rw [pow_succ 2 d] at hx hy hk
    have even := ih a (s*2) (u := fun i => u (2*i)) hz' hp' ht'
      (fun i hi => hx _ (by omega))
      (fun i hi => by rw [mul_assoc]; exact hy _ (by omega)) _ hmod
    have odd := ih (a+s) (s*2) (u := fun i => u (2*i+1)) hz' hp' ht'
      (fun i hi => hx _ (by omega))
      (fun i hi => by rw [show a+s+s*2*i=a+s*(2*i+1) by ring]; exact hy _ (by omega)) _ hmod
    have hm := magnitude (x := fun i => u (2*i+1)) (d := d) hz'
      (fun i hi => hx _ (by omega)) (k % 2^d)
    rw [build,Radix.decompose d k z hp]
    dsimp only
    have hb : k < (build (2^B) L t x d a (s*2)).data.size*2 := by rw [(charges _ _ _ _ _ _ _).1]; exact hk
    rw [loadFn _ hb]
    simp only [(charges _ _ _ _ d a (s*2)).1]
    rw [butterflyEq]
    refine (rounding B (w := z^k) (by simp [norm_pow,hz]) (ht k) even odd).trans ?_
    exact growthBound B d (by linarith) hm

open Radix in
theorem error (B L : ℕ) (t x : Array VecZ) (d a s : ℕ) {z : ℂ} {A : ℝ} {u : ℕ → ℂ}
    (ha : 1 ≤ A) (hz : ‖z‖ = 1) (hp : z^(2^d) = 1)
    (ht : ∀ i, ‖unpack B (phase L t (s*i)) - z^i‖ ≤ stepSize B)
    (hx : ∀ i < 2^d, ‖u i‖ ≤ A)
    (hy : ∀ i < 2^d, ‖unpack B (load x (a+s*i)) - u i‖ ≤ 2*stepSize B)
    (k : ℕ) (hk : k < 2^d) :
    ‖unpack B (load (build (2^B) L t x d a s).data k) - dft d z u k‖ ≤
      4^d * (A+1) * stepSize B := by
  have hu : 0 ≤ stepSize B := by unfold stepSize; positivity
  exact (precisionError B L t x d a s ha hz hp ht hx hy k hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (growthLe B d)
      (by linarith : 0 ≤ A+1)) hu)

end
end Rectangles.Analysis.Line.ZTransform
