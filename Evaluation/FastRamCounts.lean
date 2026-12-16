import FastRamQuotient
import FastRamChain
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

def setupA : Block :=
  .one 3 ▷ .op .add 3 3 3 ▷ .op .add 1 3 3 ▷ .op .add 1 1 1 ▷ .op .add 3 3 1
def setupB : Block :=
  .op .add 1 3 3 ▷ .op .add 1 1 1 ▷ .op .add 1 1 1
def setupC : Block :=
  .input 0 ▷ .op .add 4 0 1 ▷ .op .add 1 4 4 ▷ .op .add 4 1 4
def stepCount : Block := setupA ▷ setupB ▷ setupC
def arcCount : Block := stepCount ▷ .op .add 4 4 3

theorem setupASpec (u : Bank w) (z : Word w) :
    ∃ t, Does z setupA u t 5 ∧ Saved u t ∧ t 2 = u 2 ∧ t 3 = ((10:ℕ):Word w) := by
  let t1 := set u 3 (wrap w 1)
  let t2 := gate t1 .add 3 3 3
  let t3 := gate t2 .add 1 3 3
  let t4 := gate t3 .add 1 1 1
  let t5 := gate t4 .add 3 3 1
  refine ⟨t5,.seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.seq (.op ..) (.op ..)))),
    ⟨rfl,rfl,rfl⟩,rfl,?_⟩
  have hc : t2 3 = ((2:ℕ):Word w) := by
    change alu .add (wrap w 1) (wrap w 1) = _
    rw [addEq,wrapEq,← Nat.cast_add]
  have hd : t4 1 = ((8:ℕ):Word w) := by
    change alu .add (alu .add (t2 3) (t2 3)) (alu .add (t2 3) (t2 3)) = _
    rw [hc,addEq,addEq,← Nat.cast_add,← Nat.cast_add]
  have he : t5 3 = ((10:ℕ):Word w) := by
    change alu .add (t2 3) (t4 1) = _
    rw [hc,hd,addEq,← Nat.cast_add]
  exact he

theorem setupBSpec (t5 : Bank w) (z : Word w) (he : t5 3 = ((10:ℕ):Word w)) :
    ∃ t, Does z setupB t5 t 3 ∧ Saved t5 t ∧ t 2 = t5 2 ∧ t 3 = t5 3 ∧
      t 1 = ((80:ℕ):Word w) := by
  let t6 := gate t5 .add 1 3 3
  let t7 := gate t6 .add 1 1 1
  let t8 := gate t7 .add 1 1 1
  refine ⟨t8,.seq (.op ..) (.seq (.op ..) (.op ..)),⟨rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  have hf : t8 1 = ((80:ℕ):Word w) := by
    change alu .add (alu .add (alu .add (t5 3) (t5 3)) (alu .add (t5 3) (t5 3)))
      (alu .add (alu .add (t5 3) (t5 3)) (alu .add (t5 3) (t5 3))) = _
    rw [he,addEq,addEq,addEq,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
  exact hf

theorem stepCountSpec (s : Bank w) (H : ℕ) :
    ∃ t, Does (H:Word w) stepCount s t 13 ∧ Saved s t ∧ t 2 = s 2 ∧
      t 3 = ((10:ℕ):Word w) ∧ t 4 = (Seeds.steps H:Word w) := by
  obtain ⟨a,ha,sa,h2,h3⟩ := setupASpec s H
  obtain ⟨u,hb,sb,g2,g3,h1⟩ := setupBSpec a H h3
  let t8 := set (gate u .sub 0 0 0) 0 (H:Word w)
  let t9 := gate t8 .add 4 0 1
  let t10 := gate t9 .add 1 4 4
  let t11 := gate t10 .add 4 1 4
  refine ⟨t11,.seq ha (.seq hb (.seq (.input ..) (.seq (.op ..) (.seq (.op ..) (.op ..))))),
    sa.trans sb,g2.trans h2,g3.trans h3,?_⟩
  have hf : t8 1 = ((80:ℕ):Word w) := h1
  have hg : t9 4 = ((H+80:ℕ):Word w) := by
    change alu .add (H:Word w) (t8 1) = _
    rw [hf,addEq,← Nat.cast_add]
  change alu .add (alu .add (t9 4) (t9 4)) (t9 4) = _
  rw [hg,addEq,addEq,← Nat.cast_add,← Nat.cast_add,Seeds.steps]
  congr 1
  omega

theorem arcCountSpec (s : Bank w) (H : ℕ) :
    ∃ t, Does (H:Word w) arcCount s t 14 ∧ Saved s t ∧ t 2 = s 2 ∧
      t 4 = ((Seeds.steps H+10:ℕ):Word w) := by
  obtain ⟨u,h,hs,h2,h3,h4⟩ := stepCountSpec s H
  refine ⟨gate u .add 4 4 3,.seq h (.op ..),hs,h2,?_⟩
  change alu .add (u 4) (u 3) = _
  rw [addEq,h3,h4,← Nat.cast_add]

