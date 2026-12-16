import NodeDelta
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m a r : ℕ} {w p : Bool} {C : Child} {R : Reader} {xs : List ℕ}

def nodeRoll (N d D m : ℕ) (w p : Bool) (R : Reader) (C : Child) (j : ℕ) (prev : Array Stack) :=
  let a := j*d
  let r := (j+1)*d
  let l := a/D*D
  Array.ofFn fun k : Fin (bins N m) =>
    let t := representative N m k.val
    let v := inheritedAt N t r C ++ [(m,storeV N (differenceV N R d t m l a r w p C))]
    if l = a then v else mergeStack (prev.getD k.val []) v

def nodeRolled (N d D m : ℕ) (w p : Bool) (R : Reader) (C : Child) : ℕ → Array Stack
  | 0 => #[]
  | j+1 => nodeRoll N d D m w p R C j (nodeRolled N d D m w p R C j)

def nodeTable (N d D m : ℕ) (w p : Bool) (R : Reader) (C : Child) :=
  scan #[] (nodeRoll N d D m w p R C) (N.sqrt/d)

set_option maxHeartbeats 650000 in
theorem nodeRolledOK (hn : 2 ≤ N) (hd : 0 < d) (hv : d ∣ D)
    (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hw : spans N d D m)
    (hdv : leafM N ∣ d) (hR : precise N R) (hf : seedOK N d m w p xs (feedOf N C)) (hs : s < grid N) (j : ℕ) (hj : 0 < j) (hr : j*d ≤ N.sqrt) :
    let A := (nodeRolled N d D m w p R C j).getD (cellNumber N s m) []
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
    let z := feedOf N C t a r
    let x := differenceV N R d t m l a r w p C
    let v := inheritedAt N t r C ++ [(m,storeV N x)]
    obtain ⟨h1,h2,h3,h4⟩ := hf s t a r hs ht ha hr hu
    have hi := (feedJobs hdv ha t m w p C).1
    have hx : v.map Prod.fst = xs ++ [m] := by simp only [v,hi,List.map_append,h1,List.map_cons,List.map_nil]
    have hdn : d ≤ N := by
      have hh := hr.trans (Nat.sqrt_le_self N)
      change r ≤ N at hh
      omega
    have hdiff (i : Fin 94) :
        ‖x i - (nodeValues N s m w p z.2 - nodeValues N s m w p (cut N s m l a r)) i‖ ≤ deltaV N := by
      have hu' := differenceBound hR hn hdn t m l a r w p C i
      rw [differenceExact hn hm ht hdv ha] at hu'
      exact hu'
    have hw' := hw r hr hu
    rw [he] at hw'
    have hacc : accurate N s w p (newFar N s m l a r) v :=
      by
        unfold v
        rw [hi]
        exact approxInsert hn hm hk hl hr hw' h2 (h3 l) hdiff h4
    have hh : (nodeRolled N d D m w p R C (j+1)).getD (cellNumber N s m) [] =
        if l = a then v else mergeStack ((nodeRolled N d D m w p R C j).getD (cellNumber N s m) []) v := by
      rw [nodeRolled,nodeRoll]
      dsimp only
      rw [tabGet _ _ (binRange hs hb)]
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

theorem nodeTableOK (hn : 2 ≤ N) (hd : 0 < d) (hv : d ∣ D)
    (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hw : spans N d D m)
    (hdv : leafM N ∣ d) (hR : precise N R) (hf : seedOK N d m w p xs (feedOf N C)) :
    rowOK N d D m w p (xs ++ [m]) (nodeTable N d D m w p R C) := by
  intro s b hs hb hr hu
  have he := Nat.div_mul_cancel hu
  have hh := nodeRolledOK hn hd hv hm hk hw hdv hR hf hs (b/d) (Nat.div_pos (Nat.le_of_dvd hb hu) hd) (he.le.trans hr)
  rw [he] at hh
  dsimp only [nodeTable]
  rw [scanEq (#[] : Array Stack) (nodeRoll N d D m w p R C) (nodeRolled N d D m w p R C)
    rfl (fun _ => rfl) (show b/d ≤ N.sqrt/d from Nat.div_le_div_right hr)]
  exact hh

end Rectangles.Analysis.Line
