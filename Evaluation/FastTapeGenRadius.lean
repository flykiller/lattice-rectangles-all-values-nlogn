import FastTapeGenPower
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

def byTen : Block :=
  .op .bor 0 5 5 ▷ .one 3 ▷ .op .shr 1 4 3 ▷ .op .shr 4 1 3 ▷ .op .shr 4 4 3 ▷
  .op .add 1 1 4 ▷ .op .shr 4 4 3 ▷ .op .sub 2 2 2 ▷ division ▷ .op .bor 4 2 2

theorem Calc.ten (hf : Calc E f) : Calc E (fun x => f x / 10) := by
  obtain ⟨c,hc⟩ := hf.size
  have hg := (const E 16).mul (hf.log.exp hf.size.log)
  refine binary byTen hf hg ⟨c,fun x => (Nat.div_le_self _ _).trans (hc x)⟩ ?_
  intro x w hw h1 h2 z s h5 h4
  let k := Nat.clog 2 (f x)
  have hk : k ≤ w := Width.clogCap h1.le
  let a := gate s .bor 0 5 5
  let b := set a 3 (wrap w 1)
  let u := gate b .shr 1 4 3
  let v := gate u .shr 4 1 3
  let q := gate v .shr 4 4 3
  let t := gate q .add 1 1 4
  let l := gate t .shr 4 4 3
  let r := gate l .sub 2 2 2
  have e3 : b 3 = 1 := by change wrap w 1 = _; rw [wrapEq,Nat.cast_one]
  have e0 : (r 0).val = f x := by
    change (alu .bor (s 5) (s 5)).val = _
    rw [copyEq,h5,valNat h1]
  have h0 : 0 < w := by omega
  change 16*2^k < 2^w at h2
  have eu : (u 1).val = 8*2^k := by
    change (alu .shr (s 4) (b 3)).val = _
    rw [e3,half h0,h4,valNat h2]; omega
  have eq : (q 4).val = 2*2^k := by
    change (alu .shr (alu .shr (u 1) (b 3)) (b 3)).val = _
    rw [e3,half h0,half h0,eu]; omega
  have e1 : (r 1).val = 10*2^k := by
    change (alu .add (u 1) (q 4)).val = _
    rw [addEq,Fin.val_add,eq,eu,Nat.mod_eq_of_lt (by omega)]; omega
  have e4 : (r 4).val = 2^k := by
    change (alu .shr (q 4) (b 3)).val = _
    rw [e3,half h0,eq]; omega
  have pos : 0 < (2:ℕ)^k := by positivity
  have ep : f x ≤ 2^k := Nat.le_pow_clog (by decide) _
  obtain ⟨y,hy,_,ey⟩ := divideSpec h0 z r (by decide : 0 < 10) (by rw [e4,e1]) (by omega) e4
  have hq := quotaLo hw
  refine ⟨gate y .bor 4 2 2,((Does.op s .bor 0 5 5).bound.seq ((Does.one a 3).bound.seq
    ((Does.op b .shr 1 4 3).bound.seq ((Does.op u .shr 4 1 3).bound.seq
    ((Does.op v .shr 4 4 3).bound.seq ((Does.op q .add 1 1 4).bound.seq
    ((Does.op t .shr 4 4 3).bound.seq ((Does.op l .sub 2 2 2).bound.seq
    (hy.seq (Does.op y .bor 4 2 2).bound))))))))).up (by omega),?_⟩
  have ez : r 2 = 0 := Fin.ext (clear l 2)
  change alu .bor (y 2) (y 2) = _
  rw [copyEq,ey,ez,zero_add,e0]

