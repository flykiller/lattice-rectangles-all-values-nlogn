import FixedReader
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Safe Far Finset _root_.Rectangles.Analysis.Tree
open Nodal (valid feeds baseFeeds childFeeds scanCongr)
open scoped Classical
variable {N t d D m a r l u : ℕ} {w p : Bool} {C : Child}
variable {R S : Reader}

def agrees (N : ℕ) (R S : Reader) :=
  ∀ t m w p q, 0 < m → valid N m q → R t m w p q = S t m w p q

theorem deltaEq (hRS : agrees N R S) (hm : 0 < m) (hk : baseScale N ≤ m) (hc : m ≤ ceilingScale N)
    (hf : feeds N d m C) (he : a+d = r) (hr : r ≤ N.sqrt) (hl : l ≤ a)
    (hs : r-l ≤ 2*rad N*m) (t : ℕ) (w p : Bool) :
    differenceV N R d t m l a r w p C =
    differenceV N S d t m l a r w p C := by
  have hx (q : Job) (h : valid N m q) :
      R t m w p q = S t m w p q := hRS _ _ _ _ _ hm h
  have ha : valid N m (.focused m l a) := ⟨hk,hc,dvd_refl _,hl,by omega,by omega⟩
  have hb : valid N m (.focused m l r) := ⟨hk,hc,dvd_refl _,by omega,hr,hs⟩
  simp only [differenceV,hx _ ha,hx _ hb]
  exact congrArg (· - _) (sum_congr rfl fun i hi => hx _ (hf a r he hr i (mem_range.mp hi)))

theorem tableEq (hRS : agrees N R S) (hn : 2^32 ≤ N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hv : d ∣ D) (hw : spans N d D (localScale N d)) (hf : feeds N d (localScale N d) C)
    (w p : Bool) :
    nodeTable N d D (localScale N d) w p R C =
    nodeTable N d D (localScale N d) w p S C := by
  apply scanCongr
  intro i hi prev
  have hr : (i+1)*d ≤ N.sqrt := (Nat.mul_le_mul_right _ (show i+1 ≤ N.sqrt/d from hi)).trans
    (Nat.div_mul_le_self ..)
  have he : i*d+d = (i+1)*d := (Nat.succ_mul ..).symm
  have hs := hw _ hr (dvd_mul_left ..)
  rw [← parent hd hv,fullStart hd he (dvd_mul_left ..)] at hs
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  simp only [nodeRoll,deltaEq hRS hm (le_max_left _ _) (scaleCap hn ht) hf he hr
    (Nat.div_mul_le_self (i*d) D) hs]

theorem banksEq (hRS : agrees N R S) (hn : 2^32 ≤ N) (w p : Bool) :
    nodeBanks R N w p = nodeBanks S N w p := by
  let L := balanced N
  have hl := Nat.le_of_dvd L.midPos L.divides
  have hm := Nat.le_of_dvd L.topPos L.divides'
  obtain ⟨_,ht,hu,_⟩ := levels N
  have a := tableEq hRS hn L.pos (hl.trans hm) L.divides (spanChild L.midPos hu) (baseFeeds _ _ _) w p
  have b (T : Rows) := tableEq hRS hn L.midPos hm L.divides' (spanChild L.topPos ht)
    (childFeeds hn (hl.trans hm) hu T) w p
  have c (T : Rows) := tableEq hRS hn L.topPos le_rfl (dvd_zero _) (spanRoot N)
    (childFeeds hn hm ht T) w p
  simp only [nodeBanks,nodeAdvance,L] at a b c ⊢
  simp only [a,b,c]


-- This total extension is used solely to invoke the estimate for arbitrary jobs.
def complete (N : ℕ) (R : Reader) : Reader :=
  fun t m w p q => if 0 < m ∧ valid N m q then R t m w p q else runJob N t m w p q

theorem agreeComplete (N : ℕ) (R : Reader) : agrees N (complete N R) R := by
  intro t m w p q hm hv
  rw [complete,ite_eq_left ⟨hm,hv⟩]

theorem preciseComplete (hn : 2^32 ≤ N) : precise N (complete N (reader N)) := by
  intro t m w p q j
  unfold complete
  split
  · rename_i h; exact nodeBound hn h.1 h.2 t j w p
  · rw [sub_self,norm_zero]; unfold stepSize; positivity

end Rectangles.Analysis.Line.Fixed
