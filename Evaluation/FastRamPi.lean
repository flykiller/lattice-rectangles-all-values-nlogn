import FastRamArc
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (arc)
attribute [local irreducible] K D den

def initArc (b : ℕ) : Block :=
  arcCount ▷ .op .bor 6 4 4 ▷ .one 3 ▷ .op .add 7 3 3 ▷
  if b = 2 then .op .bor 7 7 7 else .op .add 7 7 3

def sumArc (b : ℕ) : Block := initArc b ▷ .loop 6 (arcBody b)

theorem initSpec (s : Bank w) (H : ℕ) (hb : 2 ≤ b) (hu : b ≤ 3) :
    ∃ t, Does (H:Word w) (initArc b) s t 18 ∧ Stage t H b 0 (s 5) := by
  obtain ⟨r,h,hs,_,h4⟩ := arcCountSpec s H
  rw [← K] at h4
  let a := gate r .bor 6 4 4
  let c := set a 3 (wrap w 1)
  let d := gate c .add 7 3 3
  have ha : d 6 = (K H:Word w) := by
    change alu .bor (r 4) (r 4) = _
    rw [copyEq,h4]
  have hd : d 7 = ((2:ℕ):Word w) := by
    change alu .add (wrap w 1) (wrap w 1) = _
    rw [addEq,wrapEq,← Nat.cast_add]
  have hx : (s 5) + ((arc b (D H) 0).acc:Word w) = s 5 := by
    change s 5 + Int.cast (0:ℤ) = _
    rw [Int.cast_zero,add_zero]
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · refine ⟨gate d .bor 7 7 7,.seq h (.seq (.op ..) (.seq (.one ..) (.seq (.op ..) (.op ..)))),
      hs.1.trans hx.symm,ha,?_⟩
    change alu .bor (d 7) (d 7) = ((2:ℕ):Word w)
    rw [copyEq,hd]
  · refine ⟨gate d .add 7 7 3,.seq h (.seq (.op ..) (.seq (.one ..) (.seq (.op ..) (.op ..)))),
      hs.1.trans hx.symm,ha,?_⟩
    change alu .add (d 7) (wrap w 1) = ((3:ℕ):Word w)
    rw [addEq,hd,wrapEq,← Nat.cast_add]

theorem sumSpec (s : Bank w) (hw : 7*K H+4 < w) (hb : 2 ≤ b) (hu : b ≤ 3) :
    ∃ t, Bound (H:Word w) (sumArc b) s t (arcWork w H*K H+19) ∧
      t 5 = s 5 + ((arc b (D H) (K H)).acc:Word w) := by
  obtain ⟨r,h,hs⟩ := initSpec s H hb hu
  obtain ⟨t,ht,he⟩ := arcLoop r hw hb hu (k:=K H) (zero_add _) hs
  exact ⟨t,(h.bound.seq ht).up (by omega),he⟩

def piBlock : Block :=
  .op .sub 5 5 5 ▷ sumArc 2 ▷ sumArc 3 ▷ .op .add 5 5 5 ▷ .op .add 5 5 5

theorem piSpec (s : Bank w) (hw : 7*K H+4 < w) :
    ∃ t, Bound (H:Word w) piBlock s t (2*(arcWork w H*K H)+41) ∧
      t 5 = (Seeds.common H:Word w) := by
  let a := gate s .sub 5 5 5
  obtain ⟨u,h,he⟩ := sumSpec a hw (by decide : 2 ≤ 2) (by decide)
  obtain ⟨v,g,ge⟩ := sumSpec u hw (by decide : 2 ≤ 3) (by decide)
  let q := gate v .add 5 5 5
  let t := gate q .add 5 5 5
  refine ⟨t,?_,?_⟩
  · exact ((Does.op s .sub 5 5 5).bound.seq
      (h.seq (g.seq (Does.seq (.op v .add 5 5 5) (.op q .add 5 5 5)).bound))).up (by omega)
  · have h0 : a 5 = 0 := Fin.ext (clear s 5)
    change alu .add (alu .add (v 5) (v 5)) (alu .add (v 5) (v 5)) = _
    rw [ge,he,h0,zero_add,addEq,addEq,Seeds.common,← K,Seeds.piNum,← D,
      Int.cast_mul,Int.cast_add,Int.cast_ofNat]
    ring

