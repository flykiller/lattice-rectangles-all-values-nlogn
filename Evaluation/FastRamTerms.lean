import FastRamCounts
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

set_option maxHeartbeats 650000

open Seeds (steps arc)
def argBlock : Block :=
  arcCount ▷ .op .sub 1 4 6 ▷ .op .add 1 1 1 ▷ .one 3 ▷ .op .add 1 1 3 ▷
  .op .bor 0 7 7 ▷ multiply
def takeBlock : Block := .op .bor 1 2 2 ▷ .one 3 ▷
  .op .add 4 4 4 ▷ .op .shl 0 3 4 ▷ quotient
def termBlock := argBlock ▷ takeBlock

def K (H : ℕ) := steps H+10
def D (H : ℕ) := 2^(2*K H)
def den (H b j : ℕ) := (arc b (D H) j).power*(2*j+1)

attribute [local irreducible] K D den

theorem argSpec (s : Bank w) (hw : 0 < w) (hj : j ≤ K H)
    (h6 : s 6 = ((K H-j:ℕ):Word w)) (h7 : s 7 = ((arc b (D H) j).power:Word w)) :
    ∃ g, Bound (H:Word w) argBlock s g (10*w+21) ∧ Saved s g ∧
      g 2 = (den H b j:Word w) ∧ g 4 = (K H:Word w) := by
  obtain ⟨r,h,hs,_,h4⟩ := arcCountSpec s H
  rw [← K] at h4
  let a := gate r .sub 1 4 6
  let c := gate a .add 1 1 1
  let d := set c 3 (wrap w 1)
  let e := gate d .add 1 1 3
  let f := gate e .bor 0 7 7
  have ha : a 1 = (j:Word w) := by
    change alu .sub (r 4) (r 6) = _
    change r 4 = (K H:Word w) at h4
    rw [subEq,h4,hs.2.1,h6,Nat.cast_sub hj,sub_sub_cancel]
  have hf : f 1 = ((2*j+1:ℕ):Word w) := by
    change alu .add (alu .add (a 1) (a 1)) (wrap w 1) = _
    rw [ha,addEq,addEq,wrapEq]; push_cast; ring
  obtain ⟨g,hg,hk,he⟩ := multiplySpec (by omega) (H:Word w) f
  have hg2 : g 2 = (den H b j:Word w) := by
    rw [he,hf]
    change alu .bor (r 7) (r 7) * _ = _
    rw [copyEq,hs.2.2,h7,den,Nat.cast_mul]
  have hkeep : Saved f g := ⟨hk.2.1,hk.2.2.1,hk.2.2.2⟩
  have hf' : Saved s f := hs
  refine ⟨g,?_,hf'.trans hkeep,hg2,hk.1.trans h4⟩
  exact (h.bound.seq ((Does.op r .sub 1 4 6).bound.seq ((Does.op a .add 1 1 1).bound.seq
    ((Does.one c 3).bound.seq ((Does.op d .add 1 1 3).bound.seq
    ((Does.op e .bor 0 7 7).bound.seq hg)))))).up (by omega)

theorem takeSpec (g : Bank w) (hw : 7*K H+4 < w)
    (hb : 2 ≤ b) (hu : b ≤ 3) (hj : j ≤ K H)
    (hg2 : g 2 = (den H b j:Word w)) (hgf : g 4 = (K H:Word w)) :
    ∃ z, Bound (H:Word w) takeBlock g z (24*K H+21) ∧ Saved g z ∧
      z 2 = ((D H / den H b j:ℕ):Word w) := by
  let q := gate g .bor 1 2 2
  let t := set q 3 (wrap w 1)
  let v := gate t .add 4 4 4
  let y := gate v .shl 0 3 4
  have hy : y 4 = ((2*K H:ℕ):Word w) := by
    change alu .add (g 4) (g 4) = _
    rw [hgf,addEq,Nat.cast_mul,Nat.cast_ofNat,two_mul]
  have h1 : y 1 = (den H b j:Word w) := by
    change alu .bor (g 2) (g 2) = _
    rw [copyEq,hg2]
  have h0 : (y 0).val = D H := by
    change (alu .shl (wrap w 1) (y 4)).val = _
    rw [hy,wrapEq,Nat.cast_one,power (by omega)]
    have hv := valNat (show D H < 2^w by unfold D; exact Nat.pow_lt_pow_right (by decide) (by omega))
    unfold D at hv ⊢
    rw [Nat.cast_pow,Nat.cast_ofNat] at hv
    exact hv
  have hd : 0 < den H b j := by
    rw [den,(Seeds.arcInvariant b (D H) j hb (by unfold D; positivity)).1]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
  have hfit : den H b j*2^(2*K H) < 2^w := by
    have hu' : den H b j ≤ 2^(5*K H+4) := by unfold den D; exact (Seeds.arcSize hb hu hj).2.1
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hu') ?_
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hx : (y 0).val < 2*(den H b j*2^(2*K H)) := by
    rw [h0]
    have hh : D H ≤ den H b j*2^(2*K H) := by unfold D; exact Nat.le_mul_of_pos_left _ hd
    have hp : 0 < D H := by unfold D; positivity
    omega
  obtain ⟨z,hz,hz',hout⟩ := quotientSpec (H:Word w) y hd (by omega) h1 hy hfit hx
  rw [h0] at hout
  have hy' : Saved g y := ⟨rfl,rfl,rfl⟩
  refine ⟨z,?_,hy'.trans hz',hout⟩
  have g' := (Does.op g .bor 1 2 2).bound.seq ((Does.one q 3).bound.seq
    ((Does.op t .add 4 4 4).bound.seq ((Does.op v .shl 0 3 4).bound.seq hz)))
  exact g'.up (by omega)

theorem termSpec (s : Bank w) (hw : 7*K H+4 < w)
    (hb : 2 ≤ b) (hu : b ≤ 3) (hj : j ≤ K H)
    (h6 : s 6 = ((K H-j:ℕ):Word w)) (h7 : s 7 = ((arc b (D H) j).power:Word w)) :
    ∃ t, Bound (H:Word w) termBlock s t (10*w+24*K H+42) ∧ Saved s t ∧
      t 2 = ((D H / den H b j:ℕ):Word w) := by
  obtain ⟨g,hg,hs,h2,h4⟩ := argSpec s (by omega) hj h6 h7
  obtain ⟨t,ht,hu',hv⟩ := takeSpec g hw hb hu hj h2 h4
  exact ⟨t,(hg.seq ht).up (by omega),hs.trans hu',hv⟩


