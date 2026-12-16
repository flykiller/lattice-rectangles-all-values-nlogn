import FastTapeGenRadius
import FastTapeGenShape
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Width (scaleLo)
structure Row (n : ℕ) where
  N : ℕ
  a : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  t : ℕ
  b : ℕ
  z : ℤ
  ha : a ≤ precision N
  hi : i ≤ 514*Short.radius N
  hj : j ≤ 514*Short.radius N
  hk : k ≤ N.sqrt
  ht : t < n
  hb : b ≤ 90*Width.scale n N+1
  hz : |z| ≤ 16*(2:ℤ)^b+1

def row (n : ℕ) : Env (Row n) where
  P x := precision x.N
  pos _ := Nat.clog_pos (by decide) (by omega)
  slots := 9
  input x l := match l with
    | 0 => x.N
    | 1 => x.a
    | 2 => x.i
    | 3 => x.j
    | 4 => x.k
    | 5 => x.t
    | 6 => x.b
    | 7 => x.z.toNat
    | _ => (-x.z).toNat

theorem limitLinear (n : ℕ) : Linear (row n) (fun x => Width.limit n x.N) :=
  ⟨Width.coefficient n,fun x => Width.linear n x.N⟩
theorem bLinear (n : ℕ) : Linear (row n) (fun x => x.b) := by
  obtain ⟨c,hc⟩ := limitLinear n
  refine ⟨c,fun x => le_trans x.hb (le_trans ?_ (hc x))⟩
  have := scaleLo n x.N
  change 90*Width.scale n x.N+1 ≤ Width.limit n x.N
  rw [Width.limit,Nat.mul_succ]; omega

theorem inputSize (n l : ℕ) : Size (row n) (fun x => (row n).input x l) := by
  obtain ⟨c,hc⟩ := bLinear n
  refine ⟨c+n+20,fun x => ?_⟩
  let e := (c+n+20)*precision x.N
  have hp : 0 < precision x.N := (row n).pos x
  have he : x.b+6 ≤ e ∧ precision x.N+12 ≤ e ∧ n ≤ e := by
    have hg : x.b ≤ c*precision x.N := hc x
    have := Nat.le_mul_of_pos_right n hp
    unfold e
    rw [add_mul,add_mul]; omega
  have hs : Tensor.Cap x.N (precision x.N) :=
    (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) (x.N+2))
  have hr := ((show Tensor.Cap 514 10 by unfold Tensor.Cap; decide).times
    (Width.radiusCap x.N)).enlarge (show 10+precision x.N ≤ e by omega)
  have hz : |x.z| ≤ (2:ℤ)^e := by
    have h := x.hz
    have h1 : (1:ℤ) ≤ 2^x.b := one_le_pow₀ (by decide)
    apply le_trans _ (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) he.1)
    rw [pow_add]; omega
  have hz' := abs_le.mp hz
  change Tensor.Cap ((row n).input x l) e
  match l with
  | 0 => exact hs.enlarge (by omega)
  | 1 => exact x.ha.trans (le_trans (by omega : precision x.N ≤ e) Nat.lt_two_pow_self.le)
  | 2 => exact x.hi.trans hr
  | 3 => exact x.hj.trans hr
  | 4 => exact x.hk.trans ((Nat.sqrt_le_self _).trans (hs.enlarge (by omega)))
  | 5 => exact x.ht.le.trans (he.2.2.trans Nat.lt_two_pow_self.le)
  | 6 => exact le_trans (by omega : x.b ≤ e) Nat.lt_two_pow_self.le
  | 7 =>
    change x.z.toNat ≤ 2^e
    exact_mod_cast (show (x.z.toNat:ℤ) ≤ 2^e by omega)
  | _+8 =>
    change (-x.z).toNat ≤ 2^e
    exact_mod_cast (show ((-x.z).toNat:ℤ) ≤ 2^e by omega)

theorem input (l : ℕ) (hl : l < 9) : Calc (row n) (fun x => (row n).input x l) :=
  slot l hl (inputSize n l)

theorem radius (n : ℕ) : Calc (row n) (fun x => Short.radius x.N) := by
  have hN : Calc (row n) (fun x => x.N) := input 0 (by decide)
  have hp := (hN.add (const _ 2)).log
  have hg := hp.add (const _ 9)
  refine hg.ten.exp ?_
  exact ⟨1,fun x => by
    change (precision x.N + 9)/10 ≤ 1*precision x.N
    have : 0 < precision x.N := (row n).pos x
    omega⟩

