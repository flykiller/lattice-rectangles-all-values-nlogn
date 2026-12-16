import FastTapeLayout
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

attribute [local irreducible] K D den Seeds.common piBlock core
def rot (n i : ℕ) : Form := ⟨Digits.phase n i,0,3,fun H => [H,n,i],fun _ a =>
  .get a 4 ⋄ .save 0 4 ⋄ .cpu piBlock ⋄ .get (a+1) 1 ⋄ .get (a+2) 0 ⋄ .cpu core⟩

theorem rotOK {e : ℕ} (hn : 0 < n) (hi : i ≤ n) (hc : Tensor.Cap n e) :
    Verified (rot n i) e := by
  refine ⟨Width.rot hn hc i,fun _ => rfl,?_⟩
  intro R H hR w d a hw _ ha s M hM
  change Loaded M a [H,n,i] at hM
  let u := load s a 4 (M a)
  let v := point u 0
  let L := Function.update M 0 (v 4)
  have he : L 0 = (H:Word w) := by
    simp only [L,Function.update_self]
    exact hM.first
  have hl : Keeps M L d := by
    intro j hj
    exact Function.update_of_ne (by omega : j ≠ 0) _ _
  have hx := hM.transfer hl ha
  have hK : 7*K H+4 < w := by rw [K,Seeds.steps]; omega
  obtain ⟨t,hp,ht⟩ := piSpec v hK
  let r := load t (a+1) 1 (L (a+1))
  let q := load r (a+2) 0 (L (a+2))
  have h0 : q 0 = (i:Word w) := hx.next.next.first
  have h1 : q 1 = (n:Word w) := hx.next.first
  have h5 : q 5 = (Seeds.common H:Word w) := ht
  obtain ⟨y,hy,hy'⟩ := coreSpec q h0 h1 h5 hi hn (hc.enlarge (by omega : e ≤ R)) (by omega) hw
  have hq : ticks w H ≤ quota w := ticksBound (by omega : H ≤ R) hw
  rw [ticks] at hq
  rw [← he] at hp hy
  exact ⟨y,L,.seq (.get ..) (.seq (.save ..) (.seq (.cpu (hp.up (by omega)))
    (.seq (.get ..) (.seq (.get ..) (.cpu (hy.up (by omega))))))),hl,hy'⟩

