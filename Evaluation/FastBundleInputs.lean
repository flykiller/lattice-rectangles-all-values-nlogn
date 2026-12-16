import FastBlockCaps
import FastPoleRows
import RoundBasic

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open Online (blockCap mag sqGet)
variable {L D n q e N : ℕ} {u : Box.Block} {z : VecZ} {t : Leaf}

theorem signedEntry (hz : Fixed.fits D z) (hd : D ≤ L) : Bounded L z :=
  (show Bounded (D-1) z from ⟨hz.1.le,hz.2.le⟩).up (by omega)

def leafStored (D n k : ℕ) (t : Leaf) :=
  ∀ i < n, ∀ j ≤ i, ∀ p : Bool, let v := fetchPair t i j
    Fixed.fits D ((if p then v.2 else v.1).getD k 0)

theorem sliceValues {k : ℕ} (ht : leafStored D n k t) (hd : D ≤ L) :
    ∀ i < n, ∀ j ≤ i, Bounded L (item (slice t k n).data i j).1 ∧
      Bounded L (item (slice t k n).data i j).2 := by
  intro i hi j hj
  rw [itemEq t k hi (by omega)]
  exact ⟨signedEntry (ht i hi j hj false) hd,signedEntry (ht i hi j hj true) hd⟩

theorem blockEntry (hu : blockCap u ≤ 2^D) (i j : ℕ) :
    Bounded D ((u.sums.getD i #[]).getD j (0,0)) := by
  have hm := (sqGet (f:=mag) (a:=(0,0)) rfl u.sums i j).trans hu
  exact ⟨scalarFromAbs (Online.left hm),scalarFromAbs (Online.right hm)⟩

theorem blockDifference (hu : blockCap u ≤ 2^D) (h : Nodal.Address) (i : ℕ) :
    Bounded (D+1) (readEnds h u i).data := by
  have hr := blockEntry hu i h.stop
  have hl := blockEntry hu i h.first
  exact ⟨hr.1.diff hl.1,hr.2.diff hl.2⟩

theorem blockPoles (hu : blockCap u ≤ 2^D) (h : Nodal.Address) (q n : ℕ)
    (a : Fin 3) (e : Fin 2) {i j : ℕ} (hi : i < q) (hj : j ≤ i) :
    Bounded (D+1) (poleAt (collectAxes q n h u).data a.val e.val i j) := by
  simp only [poleAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,tabulateEq _ _ e.isLt,
    triangleEq _ hi (Nat.lt_succ_of_le hj)]
  exact blockDifference hu h _

theorem blockRegular (hu : blockCap u ≤ 2^D) (h : Nodal.Address) (q n : ℕ)
    (a : Fin 3) {i j k : ℕ} (hi : i < n) (hj : j ≤ i) (hk : k ≤ j) :
    Bounded (D+1) (regularAt (collectAxes q n h u).data a.val i j k) := by
  simp only [regularAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,
    pyramidEq _ hi (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk)]
  exact blockDifference hu h _

def partStored (L D : ℕ) : Option Reduced → Prop
  | none => True
  | some z => Bounded L z.value ∧ match z.near with
      | .flat _ => True
      | .box C (_,u) => ValidBox L C ∧ blockCap u ≤ 2^D

theorem partInput (hd : D + 1 ≤ L) {x : Option Reduced} (hx : partStored L D x) :
    smallInput L n q (emitPart q n x).data := by
  match x with
  | none => trivial
  | some ⟨v,.flat t⟩ => exact ⟨(show Bounded L v ∧ True from hx).1,trivial⟩
  | some ⟨v,.box C (h,u)⟩ =>
    change Bounded L v ∧ ValidBox L C ∧ blockCap u ≤ 2^D at hx
    obtain ⟨hv,hc,hu⟩ := hx
    exact hc.small (V:=(collectAxes q n h u).data) hv
      (fun a e _ hi _ hj => (blockPoles hu h q n a e hi hj).up hd)
      (fun a _ hi _ hj _ hk => (blockRegular hu h q n a hi hj hk).up hd)
      (corners C h u).data

def endStored (L D B n N e : ℕ) : Option EndData → Prop
  | none => True
  | some z => partStored L D z.high ∧ partStored L D z.mid ∧ partStored L D z.low ∧
      leafStored B n (e-floorBlock (width N 2) e) z.tail

theorem emittedBundle {B : ℕ} (hd : D + 1 ≤ L) (hb : B ≤ L) {x : Option EndData}
    (hx : endStored L D B n N e x) (q : ℕ) :
    ∀ t, (emit q n (narrow N e n x).data).data = some t → bundleInput L n q t := by
  cases x with
  | none => simp [narrow,emit]
  | some z =>
    intro t ht
    simp only [narrow,emit,Option.some.injEq] at ht
    subst t
    rw [endStored] at hx
    exact ⟨partInput hd hx.1,partInput hd hx.2.1,partInput hd hx.2.2.1,
      sliceValues hx.2.2.2 hb⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
