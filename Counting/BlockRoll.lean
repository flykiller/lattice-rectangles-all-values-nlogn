import BlockFeed
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m a r : ℕ} {w p : Bool} {F : Supply} {xs : List ℕ}

theorem anchorEq (h : a/D*D ≠ a) : start D a = a/D*D := by
  by_cases hd : D = 0
  · simp [hd,start]
  have hx := Nat.div_mul_le_self a D
  have hm : a/D ≤ (a-1)/D := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by omega)
  rw [start,le_antisymm (Nat.div_le_div_right (Nat.sub_le a 1)) hm]

def roll (N d D m : ℕ) (w p : Bool) (F : Supply) (j : ℕ) (prev : Array Stack) :=
  let a := j*d
  let r := (j+1)*d
  let l := a/D*D
  Array.ofFn fun k : Fin (bins N m) =>
    let t := representative N m k.val
    let z := F t a r
    let v := z.1 ++ correction N t m w p z.2 (cut N t m l a r)
    if l = a then v else mergeStack (prev.getD k.val []) v

def rolled (N d D m : ℕ) (w p : Bool) (F : Supply) : ℕ → Array Stack
  | 0 => #[]
  | j+1 => roll N d D m w p F j (rolled N d D m w p F j)

def materialize (N d D m : ℕ) (w p : Bool) (F : Supply) :=
  scan #[] (roll N d D m w p F) (N.sqrt/d)

def spans (N d D m : ℕ) :=
  ∀ r ≤ N.sqrt, d ∣ r → r-start D r ≤ 2*rad N*m

set_option maxHeartbeats 350000 in
theorem rolledOK (hn : 2 ≤ N) (hd : 0 < d) (hv : d ∣ D)
    (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hw : spans N d D m)
    (hf : seedOK N d m w p xs F) (hs : s < grid N) (j : ℕ) (hj : 0 < j) (hr : j*d ≤ N.sqrt) :
    let A := (rolled N d D m w p F j).getD (cellNumber N s m) []
    A.map Prod.fst = xs ++ [m] ∧ accurate N s w p (outside N s m (start D (j*d)) (j*d)) A := by
  induction j with
  | zero => omega
  | succ j ih =>
    let a := j*d
    let r := (j+1)*d
    let l := a/D*D
    let t := representative N m (cellNumber N s m)
    have ha : a+d = r := (Nat.succ_mul ..).symm
    have hu : d ∣ r := dvd_mul_left ..
    have hl : l ≤ a := Nat.div_mul_le_self ..
    have he : start D r = l := by rw [← parent hd hv,fullStart hd ha hu]
    have hb : 0 < bins N m := by
      have := Nat.sqrt_pos.mpr (by omega : 0 < N)
      unfold bins; positivity
    have ht : cellNumber N t m = cellNumber N s m := representativeEq hb s
    let z := F t a r
    let v := z.1 ++ correction N s m w p z.2 (cut N s m l a r)
    obtain ⟨h1,h2,h3,h4⟩ := hf s t a r hs ht ha hr hu
    have hx : v.map Prod.fst = xs ++ [m] := by simp only [v,z,List.map_append,h1,correction,List.map_cons,List.map_nil]
    have hw' := hw r hr hu
    rw [he] at hw'
    have hacc : accurate N s w p (newFar N s m l a r) v :=
      insertBound hn hm hk hl hr hw' h2 (h3 l) h4
    have hh : (rolled N d D m w p F (j+1)).getD (cellNumber N s m) [] =
        if l = a then v else mergeStack ((rolled N d D m w p F j).getD (cellNumber N s m) []) v := by
      rw [rolled,roll]
      dsimp only
      rw [tabGet _ _ (binRange hs hb)]
      dsimp only
      unfold t at ht
      simp only [v,z,t,l,r,a,cut,clusterSame hn hm ht,correctionSame hn hm ht]
    dsimp only
    rw [hh,he]
    split
    · rename_i h
      rw [show outside N s m l r = newFar N s m l a r by rw [h]; rfl]
      exact ⟨hx,hacc⟩
    · rename_i h
      have hj' : 0 < j := Nat.pos_of_ne_zero (fun hz => h (by simp [l,a,hz]))
      obtain ⟨hprev,hgood⟩ := ih hj' (by change a ≤ N.sqrt; change r ≤ N.sqrt at hr; omega)
      rw [anchorEq h] at hgood
      obtain ⟨hmap,heval⟩ := mergeEval N s (hprev.trans hx.symm)
      refine ⟨hmap.trans hprev,?_⟩
      rw [outsideSplit hl (show a ≤ r by omega)]
      apply accAdd hgood hacc _ heval
      exact disjoint_left.mpr fun _ h1 h2 =>
        (not_lt.mpr (mem_Ioc.mp (mem_sdiff.mp h1).1).2) (mem_Ioc.mp (mem_sdiff.mp h2).1).1

theorem materializeOK (hn : 2 ≤ N) (hd : 0 < d) (hv : d ∣ D)
    (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hw : spans N d D m)
    (hf : seedOK N d m w p xs F) :
    rowOK N d D m w p (xs ++ [m]) (materialize N d D m w p F) := by
  intro s b hs hb hr hu
  have he := Nat.div_mul_cancel hu
  have hh := rolledOK hn hd hv hm hk hw hf hs (b/d) (Nat.div_pos (Nat.le_of_dvd hb hu) hd) (he.le.trans hr)
  rw [he] at hh
  dsimp only [materialize]
  rw [scanEq (#[] : Array Stack) (roll N d D m w p F) (rolled N d D m w p F)
    rfl (fun _ => rfl) (show b/d ≤ N.sqrt/d from Nat.div_le_div_right hr)]
  exact hh

end Rectangles.Analysis.Line
