import FastTapeGenCoords
import FastTapeGenCompile
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Width (scaleLo)
open Tensor (Cap)
def RealForm (n : ℕ) (p : Form) := ∃ z, CyclicRow.Exact n p.code z

structure Ready (p : Family n) (e : Row n → ℕ) : Prop where
  shape : Shape (row n) p
  ok : ∀ x, Verified (p x) (e x)
  real : ∀ x, RealForm n (p x)

variable {p q : Family n} {u v : Row n → ℕ}
theorem Ready.up (hp : Ready p u) (h : ∀ x, u x ≤ v x) : Ready p v :=
  ⟨hp.shape,fun x => (hp.ok x).up (h x),hp.real⟩

theorem litReady (h : Calc (row n) u) (g : ∀ x, Cap (u x) (v x)) :
    Ready (fun x => lit (u x)) v :=
  ⟨h.num,fun x => litOK (g x),fun x => ⟨_,natural n (u x)⟩⟩

theorem Ready.mul (hp : Ready p u) (hq : Ready q v) :
    Ready (fun x => times (p x) (q x)) (fun x => 2*max (u x) (v x)+5) := by
  refine ⟨hp.shape.times hq.shape,fun x => (hp.ok x).timesOK (hq.ok x),?_⟩
  intro x
  obtain ⟨_,a⟩ := hp.real x
  obtain ⟨_,b⟩ := hq.real x
  exact ⟨_,a.times b⟩

theorem Ready.plus (hp : Ready p u) (hq : Ready q v) :
    Ready (fun x => plus (p x) (q x)) (fun x => max (u x) (v x)+3) := by
  refine ⟨hp.shape.plus hq.shape,fun x => (hp.ok x).plusOK (hq.ok x),?_⟩
  intro x
  obtain ⟨_,a⟩ := hp.real x
  obtain ⟨_,b⟩ := hq.real x
  exact ⟨_,a.plus b⟩

theorem Ready.sub (hp : Ready p u) (hq : Ready q v) :
    Ready (fun x => diff (p x) (q x)) (fun x => max (u x) (v x)+3) := by
  refine ⟨hp.shape.diff hq.shape,fun x => (hp.ok x).diffOK (hq.ok x),?_⟩
  intro x
  obtain ⟨_,a⟩ := hp.real x
  obtain ⟨_,b⟩ := hq.real x
  exact ⟨_,a.minus b⟩
def S (x : Row n) := Width.scale n x.N
theorem lo (x : Row n) : precision x.N+32+n ≤ S x := scaleLo _ _

theorem Ready.decides (hn : 0 < n) (hp : Ready p u) (hu : ∀ x, u x+3 ≤ 700*S x) :
    Decides (row n) (fun x => nonneg n (p x).code) :=
  hp.shape.compile n hn hp.real _ (limitLinear n) (fun x =>
    ⟨_,hp.ok x,Width.limitLo (hu x)⟩)

theorem coordsReady (hn : n = Nodal.orders) :
    Ready (re n) (fun x => 5*S x) ∧ Ready (im n) (fun x => 5*S x) := by
  have he (x : Row n) :
      RealForm n (re n x) ∧ RealForm n (im n x) := by
    subst n
    have hh := coordEq x.N x.a x.i x.j x.k ⟨x.t,x.ht⟩
    exact ⟨⟨_,hh.re⟩,⟨_,hh.im⟩⟩
  obtain ⟨hr,hi⟩ := coordShape n
  exact ⟨⟨hr,fun x => (coordsOK x.ht x.ha x.hi x.hj x.hk).1,fun x => (he x).1⟩,
    ⟨hi,fun x => (coordsOK x.ht x.ha x.hi x.hj x.hk).2,fun x => (he x).2⟩⟩

