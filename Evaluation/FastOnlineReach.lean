import FastAdaptiveLayout
import FastOnlineField
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

variable {Y : ℕ}

theorem planBound (hs : s < grid N) {z : Level.Plan} (hz : planSize z ≤ Y)
    (n q m : ℕ) (T : Box.Store) (w p : Bool) :
    Fields.nearLimit n q N s m w p (some (packNear q n
      (Level.fetch N T s (denominator N) z)).data) ≤ fieldCap n q N m Y (boxCap T) w := by
  cases z with
  | flat => exact Nat.zero_le _
  | box C h g =>
    have hc : chartSize (Box.orient N s (denominator N) C) ≤ Y := by
      unfold Box.orient
      split
      · exact (max_le_iff.mp hz).2
      · exact (max_le_iff.mp hz).1
    exact fieldBound hs hc (directCap N T _ _ _) _ w p

theorem accessBound (hs : s < grid N) (n q m : ℕ) (T : Box.Store) (w p : Bool)
    (t : BankZ) {H : Index} (h : square planSize H ≤ Y) (d D e : ℕ) :
    let v := (access N T H t s d D e).data
    Fields.nearLimit n q N s m w p (Parts.boxes (emitPart q n (Level.reduce N s v).data).data)
      ≤ fieldCap n q N m Y (boxCap T) w := by
  rw [access]
  split
  · exact Nat.zero_le _
  · let z := atCell N s d e H
    have hz : planSize z ≤ Y := (sqGet (f:=planSize) (a:=.flat .empty) rfl H _ _).trans h
    change Fields.nearLimit n q N s m w p
      (some (packNear q n (gather N T s (denominator N) z).data).data) ≤ _
    rw [(gatherEq ..).1]
    exact planBound hs hz n q m T w p

def endpointLimit (n q N s m : ℕ) (w p : Bool) : Option Bundle → ℕ
  | none => 0
  | some z =>
    let f := fun t => Fields.nearLimit n q N s m w p (Parts.boxes t)
    f z.high + f z.mid + f z.low

theorem prefixBound (hs : s < grid N) (n q m : ℕ) (A : PreparedZ) (w p : Bool) (e : ℕ) :
    let v := (readPrefix N s A e).data
    let x := (emit q n (narrow N e n (Level.finish N s v).data).data).data
    endpointLimit n q N s m w p x ≤ endpointCap n q N m A w := by
  have hh : square planSize A.plans.high ≤ maxChart A.plans := le_max_left ..
  have hm : square planSize A.plans.mid ≤ maxChart A.plans :=
    le_trans (le_max_left ..) (le_max_right ..)
  have hl : square planSize A.plans.low ≤ maxChart A.plans :=
    le_trans (le_max_right ..) (le_max_right ..)
  rw [readPrefix]
  split
  · exact Nat.zero_le _
  · have H := accessBound (Y:=maxChart A.plans) hs n q m A.boxes w p
    exact Nat.add_le_add (Nat.add_le_add
      (H A.layers.high hh (width N 4) 0 (floorBlock (width N 4) e))
      (H A.layers.mid hm (width N 3) (width N 4) (floorBlock (width N 3) e)))
      (H A.layers.low hl (width N 2) (width N 3) (floorBlock (width N 2) e))

theorem endsBound (hs : s < grid N) (n q m : ℕ) (A : PreparedZ) (w p : Bool) (l r : ℕ) :
    let v := (readInterval N s q n A l r).data
    endpointLimit n q N s m w p v.1 + endpointLimit n q N s m w p v.2 ≤
      endpointCap n q N m A w + endpointCap n q N m A w := by
  simp only [readInterval,withLeaves,extractRange]
  rw [Level.query]
  split
  · exact Nat.add_le_add (prefixBound hs n q m A w p r) (prefixBound hs n q m A w p (l-1))
  · exact Nat.zero_le _

theorem carries (h : Fin n → Fin orders) (q N s e m a b c k j : ℕ) (w p : Bool)
    (T : RowTables) (u : Interp.Bank n) (v : Single.Bank) (g : Regular.Bank) (z : Option Bundle) :
    let x := (serve N s n e p T z).data
    let y := Interp.convertSide n h N s a b (c+1) p u x
    let r := Single.convert N s N.sqrt c w p v y
    Fields.sideLimit n q N s m w p (Parts.side n N s k e j w p g r) =
      endpointLimit n q N s m w p z := by
  cases z <;> rfl

theorem finalBound (hs : s < grid N) (h : Fin n → Fin orders) (q m a b c k j l r : ℕ)
    (w p : Bool) (A : PreparedZ) (T : RowTables) (u : Interp.Bank n) (v : Single.Bank)
    (g : Regular.Bank) :
    let x := (sampleInterval N s q n p A T l r).data
    let y := Interp.runWith n h N s a b (c+1) p u x
    let z := Single.applyBoth N s N.sqrt c w p v y
    let t := Parts.runWith n N s k l r j w p g z
    Fields.budget n q N s m w p t ≤ endpointCap n q N m A w + endpointCap n q N m A w := by
  simp only [sampleInterval,Interp.runWith,Single.applyBoth,Parts.runWith,Fields.budget,carries]
  exact endsBound hs n q m A w p l r

