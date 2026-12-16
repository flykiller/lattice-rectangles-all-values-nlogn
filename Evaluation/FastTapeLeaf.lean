import FastTapeLayout
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {p : Form} {e : ℕ}

def lit (i : ℕ) : Form := ⟨num i,0,2,fun H => [i,H],fun _ a =>
  .get a 4 ⋄ .get (a+1) 6 ⋄ .cpu (.op .shl 4 4 6 ▷ .op .sub 5 5 5)⟩
def unit : Form := ⟨imag,0,1,fun H => [H],fun _ a =>
  .get a 6 ⋄ .cpu (.one 5 ▷ .op .shl 5 5 6 ▷ .op .sub 4 4 4)⟩
def flip (p : Form) : Form :=
  ⟨neg p.code,p.level,p.span,p.args,fun d a => p.body d a ⋄ minus⟩

theorem shiftEq (x : Word w) (hh : H < w) : alu .shl x (H:Word w) = x*2^H := by
  simp only [alu,valNat (hh.trans Nat.lt_two_pow_self),ite_eq_left hh,Nat.shiftLeft_eq,
    wrapEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,castVal]

theorem litOK (h : Tensor.Cap i e) : Verified (lit i) e := by
  refine ⟨Width.lit h,fun _ => rfl,?_⟩
  intro R H hR w d a hw _ _ s M hM
  change Loaded M a [i,H] at hM
  let u := load s a 4 (M a)
  let v := load u (a+1) 6 (M (a+1))
  let r := gate v .shl 4 4 6
  let t := gate r .sub 5 5 5
  have := quotaLo (show 1800 ≤ w by omega)
  refine ⟨t,M,.seq (.get ..) (.seq (.get ..) (.cpu (((Does.op v .shl 4 4 6).bound.seq
    (Does.op r .sub 5 5 5).bound).up (by omega)))),fun _ _ => rfl,?_,?_⟩
  · change alu .shl (M a) (M (a+1)) = Int.cast ((i:ℤ)*2^H)
    rw [hM.first,hM.next.first,shiftEq _ (by omega)]
    push_cast; rfl
  · change alu .sub (s 5) (s 5) = Int.cast 0
    rw [subEq,sub_self,Int.cast_zero]

theorem unitOK : Verified unit 0 := by
  refine ⟨Width.unit,fun _ => rfl,?_⟩
  intro R H hR w d a hw _ _ s M hM
  change Loaded M a [H] at hM
  let u := load s a 6 (M a)
  let v := set u 5 (wrap w 1)
  let r := gate v .shl 5 5 6
  let t := gate r .sub 4 4 4
  have := quotaLo (show 1800 ≤ w by omega)
  refine ⟨t,M,.seq (.get ..) (.cpu (((Does.one u 5).bound.seq
    ((Does.op v .shl 5 5 6).bound.seq (Does.op r .sub 4 4 4).bound)).up (by omega))),
    fun _ _ => rfl,?_,?_⟩
  · change alu .sub (s 4) (s 4) = Int.cast 0
    rw [subEq,sub_self,Int.cast_zero]
  · change alu .shl (wrap w 1) (M a) = Int.cast ((2:ℤ)^H)
    rw [hM.first,wrapEq,Nat.cast_one,power (by omega)]
    push_cast; rfl

theorem Verified.flipOK (hp : Verified p e) : Verified (flip p) e := by
  refine ⟨hp.budget.flip,hp.size,?_⟩
  intro R H hR w d a hw hd ha s M hM
  obtain ⟨t,L,ht,hl,hv⟩ := hp.works hR hw hd ha s M hM
  obtain ⟨v,hg,he⟩ := minusSpec L (by omega) hv
  exact ⟨v,L,ht.seq hg,hl,he⟩

