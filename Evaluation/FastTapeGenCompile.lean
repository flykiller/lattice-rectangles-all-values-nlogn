import FastTapeGenShape
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

variable {p : X → Form}
def Decides (E : Env X) (v : X → Bool) : Prop :=
  ∃ (u : Part) (c : ℕ), ∀ (x : X) {w : ℕ}, c*E.P x ≤ w → ∀ (s : Bank w) (M : Mem w),
    Given E x M → ∃ t L, Run u s M t L ∧ (t 5).val = (v x).toNat

theorem Shape.compile (hp : Shape E p) (n : ℕ) (hn : 0 < n)
    (h : ∀ x, ∃ z, CyclicRow.Exact n (p x).code z)
    (lim : X → ℕ) (hl : Linear E lim)
    (hb : ∀ x, ∃ e, Verified (p x) e ∧ (e+1)*(4*n)+e+3 ≤ lim x) :
    Decides E (fun x => nonneg n (p x).code) := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨.cpu (.one 0),1,fun x => (he.false x).elim⟩
  | inr ne =>
    obtain ⟨y⟩ := ne
    let d := E.slots+(p y).level
    obtain ⟨u,i,hu⟩ := (hp.args n).write (show E.slots ≤ d+1 by unfold d; omega)
    obtain ⟨j,hj⟩ := hl
    refine ⟨u ⋄ test (p y) d (d+1),i+22*j+1800,?_⟩
    intro x w hw s M hm
    rw [add_mul,add_mul,mul_assoc] at hw
    have hg := Nat.le_mul_of_pos_right 1800 (E.pos x)
    have ht := Nat.mul_le_mul_left 22 (hj x)
    obtain ⟨r,D,hr,_,hD⟩ := hu x (by omega) (by omega) s M hm
    obtain ⟨e,he,hb'⟩ := hb x
    obtain ⟨z,hz⟩ := h x
    have hd : (p x).level ≤ d := by rw [hp.level x y]; exact Nat.le_add_left _ _
    obtain ⟨t,L,hq,hk,ht'⟩ := signSpec he hz hn hb' (by omega : 22*lim x+1800 ≤ w)
      hd (Nat.lt_succ_self d) r D hD
    rw [test,hp.body x y] at hq
    exact ⟨t,L,hr.seq hq,ht'⟩

