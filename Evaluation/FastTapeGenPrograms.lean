import FastTapeGenTests
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Nodal (orders)
def ceiling (f : Test → ℕ) :=
  f .cutoff + f (.size false) + f (.size true) +
    f (.round false false) + f (.round false true) +
    f (.round true false) + f (.round true true)

theorem ceilBound (f : Test → ℕ) (q : Test) : f q ≤ ceiling f := by
  unfold ceiling
  cases q with
  | cutoff => omega
  | size b => cases b <;> omega
  | round b i => cases b <;> cases i <;> omega

def Sim (n : ℕ) (code : Test → Program) (A B C : ℕ) :=
  ∀ (q : Test) (x : Row n), 2^32 ≤ x.N →
    let w := A*precision x.N
    let m := x.N+B
    Fits (code q) x.N w m ∧
    ∀ (s : Bank w) (M : Mem w), Given (row n) x M →
      ∃ (r : State w) (k b : ℕ), Runs (code q) m (⟨0,s,M⟩ : State w) r k b ∧
        k ≤ C*(precision x.N+1)^2 ∧ b ≤ C*(precision x.N+1)^3 ∧
        (r.reg 5).val = (expected q x).toNat

theorem charges {a b d c j : ℕ} (ht : a ≤ b) (hw : w = d*j)
    (hk : k ≤ a*w^2) (hb : c ≤ 6*a*w^3) :
    k ≤ (b*d^2+6*b*d^3)*(j+1)^2 ∧ c ≤ (b*d^2+6*b*d^3)*(j+1)^3 := by
  subst w
  rw [mul_pow,← mul_assoc] at hk hb
  exact ⟨hk.trans (Nat.mul_le_mul ((Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _))
    (Nat.pow_le_pow_left (by omega) _)),
    hb.trans (Nat.mul_le_mul ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)).trans
      (Nat.le_add_left _ _)) (Nat.pow_le_pow_left (by omega) _))⟩

theorem programs (hn : n = orders) (minimum : ℕ) :
    ∃ code A B C, minimum < A ∧ Sim n code A B C := by
  classical
  have hp := suite hn
  unfold Decides at hp
  choose u c hc using hp
  let B := ceiling (fun q => (u q).room+(u q).len+1)
  let A := ceiling c+B+2+minimum
  let D := ceiling (fun q => (u q).time 1+1)
  refine ⟨fun q => closed (u q),A,B,D*A^2+6*D*A^3,by unfold A; omega,?_⟩
  intro q x _
  let P := precision x.N
  let w := A*P
  let m := x.N+B
  have hP : 0 < P := (row n).pos x
  have ht : (u q).room+(u q).len+1 ≤ B := ceilBound (fun q => (u q).room+(u q).len+1) q
  have hn' : x.N+2 ≤ 2^P := Nat.le_pow_clog (by decide : 1 < 2) _
  have hx : P+B+1 ≤ w := by
    have := Nat.le_mul_of_pos_right B hP
    unfold w A; rw [add_mul,add_mul,add_mul]; omega
  have hm : m < 2^w := by
    have h1 : B < 2^(B+1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hx
    rw [add_assoc,pow_add] at h2
    unfold m
    nlinarith only [h1,h2,hn',show 2 ≤ 2^P by omega]
  have hN : x.N < 2^w := lt_of_le_of_lt (Nat.le_add_right _ _) hm
  have hf : Fits (closed (u q)) x.N w x.N := closedFits hN (by unfold m at hm; omega)
  refine ⟨⟨Nat.le_add_right _ _,hN,hm.le,hf.2.2.2⟩,?_⟩
  intro s M hM
  have ha : c q ≤ A := (ceilBound c q).trans (by unfold A; omega)
  obtain ⟨t,L,hr,he⟩ := hc q x (w:=w) (Nat.mul_le_mul_right P ha) s M hM
  have hu : (u q).room ≤ m := by unfold m; omega
  obtain ⟨k,b,hk,hb,hr'⟩ := hr.close hu hm (by omega)
  have hD : (u q).time 1 + 1 ≤ D := ceilBound (fun q => (u q).time 1+1) q
  have hg := charges hD (show w=A*P from rfl) hb hr'
  exact ⟨⟨(u q).len,t,L⟩,k,b,hk,hg.1,hg.2,he⟩
