import FastOnlineRows
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

def seeded (N : ℕ) (T : RowTables) : Prop :=
  ∃ u, T.kernel = Center.constants N (denominator N) u

def within (N s m : ℕ) (w p : Bool) (T : RowTables) (a b c : ℕ)
    (u : Interp.Bank orders) (v : Single.Bank) (t : RowOutput) : Prop :=
  let x := Interp.convertRow orders id N s a b (c+1) p u t
  let y := Single.finish N s N.sqrt c w p v x
  Interp.rowLimit orders id N p t ≤ rotateCap orders id N T ∧
  Single.lastIndex x ≤ N.sqrt ∧
  Regular.rowLimit orders N s m p y ≤ regularCap orders N m T

theorem jobBound {T : RowTables} (ht : seeded N T) (hs : s < grid N) {t : Level.Job}
    (h : inRange N t) (m : ℕ) (w p : Bool) (a b c : ℕ)
    (u : Interp.Bank orders) (v : Single.Bank) :
    within N s m w p T a b c u v (execute N s orders p T t).data := by
  cases t with
  | empty => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | one j => exact ⟨Nat.zero_le _,h,Nat.zero_le _⟩
  | row z =>
    refine ⟨?_,Nat.zero_le _,regBound hs h orders m p T⟩
    obtain ⟨r,hr⟩ := ht
    simp only [execute,getRow,Interp.rowLimit,rotateCap,hr]
    exact max_le_max (packetBound hs h p id 2 r T.second) (packetBound hs h p id 1 r T.first)

theorem sideBound {T : RowTables} (ht : seeded N T) (hs : s < grid N) {t : Option Bundle}
    (h : orderedJobs N s e t) (m : ℕ) (w p : Bool) (a b c : ℕ)
    (u : Interp.Bank orders) (v : Single.Bank) :
    let x := (serve N s orders e p T t).data
    let y := Interp.convertSide orders id N s a b (c+1) p u x
    let z := Single.convert N s N.sqrt c w p v y
    Interp.sideLimit orders id N p x ≤ rotateCap orders id N T ∧
    Single.top y ≤ N.sqrt ∧ Parts.sideLimit orders N s m p z ≤ regularCap orders N m T := by
  cases t with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some t =>
    have H {j : Level.Job} (hj : inRange N j) := jobBound ht hs hj m w p a b c u v
    obtain ⟨ha,hb,hc,hd⟩ := h
    obtain ⟨a1,a2,a3⟩ := H ha
    obtain ⟨b1,b2,b3⟩ := H hb
    obtain ⟨c1,c2,c3⟩ := H hc
    obtain ⟨d1,d2,d3⟩ := H hd
    exact ⟨max_le (max_le a1 b1) (max_le c1 d1),max_le (max_le a2 b2) (max_le c2 d2),
      max_le (max_le a3 b3) (max_le c3 d3)⟩

theorem inputsBound {T : RowTables} (ht : seeded N T) (hs : s < grid N)
    (A : PreparedZ) (h : let v := readInterval N s Build.Q orders A l r
      orderedJobs N s r v.data.1 ∧ orderedJobs N s (l-1) v.data.2)
    (m : ℕ) (w p : Bool) (a b c : ℕ) (u : Interp.Bank orders) (v : Single.Bank) :
    let x := (sampleInterval N s Build.Q orders p A T l r).data
    let y := Interp.runWith orders id N s a b (c+1) p u x
    let z := Single.applyBoth N s N.sqrt c w p v y
    Interp.limit orders id N p x ≤ rotateCap orders id N T ∧
    Single.indexBound y ≤ N.sqrt ∧ Parts.budget orders N s m p z ≤ regularCap orders N m T := by
  obtain ⟨a1,a2,a3⟩ := sideBound ht hs h.1 m w p a b c u v
  obtain ⟨b1,b2,b3⟩ := sideBound ht hs h.2 m w p a b c u v
  exact ⟨max_le a1 b1,max_le a2 b2,max_le a3 b3⟩

