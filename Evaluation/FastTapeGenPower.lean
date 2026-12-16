import FastTapeGenOp
import FastTapeGenLog
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

theorem Calc.log (hf : Calc E f) : Calc E (fun x => Nat.clog 2 (f x)) := by
  refine ⟨hf.size.log.size,?_⟩
  intro d hd
  obtain ⟨p,i,hp⟩ := hf.build d hd
  obtain ⟨a,ha⟩ := hf.size.small
  refine ⟨p ⋄ .cpu logOp,i+a,?_⟩
  intro x w hw he s M hm
  rw [add_mul] at he
  obtain ⟨t,L,ht,hl,h4⟩ := hp x hw (by omega) s M hm
  obtain ⟨r,hr,hv⟩ := logSpec t (L 0) hw
  rw [h4,valNat (ha x w (by omega))] at hv
  exact ⟨r,L,ht.seq (.cpu hr),hl,hv⟩

theorem Calc.exp (hf : Calc E f) (h : Linear E f) : Calc E (fun x => 2^(f x)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨⟨b,fun x => Nat.pow_le_pow_right (by decide) (hb x)⟩,?_⟩
  intro d hd
  obtain ⟨p,i,hp⟩ := hf.build d hd
  refine ⟨p ⋄ .cpu (.one 0 ▷ .op .shl 4 0 4),i+b+1,?_⟩
  intro x w hw he s M hm
  rw [add_mul,add_mul,one_mul] at he
  obtain ⟨t,L,ht,hl,h4⟩ := hp x hw (by omega) s M hm
  have := E.pos x
  have hh := quotaLo hw
  let a := set t 0 (wrap w 1)
  refine ⟨gate a .shl 4 0 4,L,ht.seq (.cpu (((Does.one t 0).bound.seq
    (Does.op a .shl 4 0 4).bound).up (by omega))),hl,?_⟩
  change alu .shl (wrap w 1) (t 4) = _
  rw [h4,wrapEq,Nat.cast_one,power (show f x < w by have := hb x; omega)]
  push_cast; rfl

theorem Calc.pow (hf : Calc E f) (n : ℕ) : Calc E (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const E 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Calc.extra (hf : Calc E f) : Calc E (fun x => Digits.extra (f x)) :=
  (((const E 4).mul hf).add (const E 4)).log

