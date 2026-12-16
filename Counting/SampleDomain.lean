import SampleReader
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N t d D m a r l u : ℕ} {w p : Bool} {C : Child}

def feeds (N d m : ℕ) (C : Child) :=
  ∀ a r, a+d = r → r ≤ N.sqrt → ∀ i < jobCount N d C, valid N m (jobAt N a r C i)

theorem baseFeeds (N d m : ℕ) : feeds N d m none := by
  intro a r he hr i hi
  change i < d/leafM N at hi
  have hh : (i+1)*leafM N ≤ d :=
    (Nat.mul_le_mul_right _ (show i+1 ≤ d/leafM N from hi)).trans (Nat.div_mul_le_self ..)
  change a+i*leafM N ≤ a+(i+1)*leafM N ∧ a+(i+1)*leafM N ≤ N.sqrt ∧
    a+(i+1)*leafM N-(a+i*leafM N) ≤ leafM N
  rw [Nat.succ_mul] at hh ⊢
  omega

theorem childFeeds (hn : 2^32 ≤ N) (hu : u ≤ (balanced N).top)
    (hl : d ≤ 2*rad N*u) (T : Rows) :
    feeds N d (localScale N d) (pickChild N u d T) := by
  unfold pickChild
  split
  · rename_i h
    intro a r he hr i _
    exact ⟨le_max_left _ _,scaleCap hn hu,h.1,by omega,hr,
      (show r-a ≤ 2*rad N*u by omega).trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩
  · exact baseFeeds _ _ _ 

theorem deltaEq (hm : 0 < m) (hk : baseScale N ≤ m) (hc : m ≤ ceilingScale N)
    (hf : feeds N d m C) (he : a+d = r) (hr : r ≤ N.sqrt) (hl : l ≤ a)
    (hs : r-l ≤ 2*rad N*m) (t : ℕ) (w p : Bool) :
    differenceV N (extend N) d t m l a r w p C =
    differenceV N (tableReader N) d t m l a r w p C := by
  have hx (q : Job) (h : valid N m q) :
      extend N t m w p q = tableReader N t m w p q := by rw [extend,ite_eq_left ⟨hm,h⟩]
  have ha : valid N m (.focused m l a) := ⟨hk,hc,dvd_refl _,hl,by omega,by omega⟩
  have hb : valid N m (.focused m l r) := ⟨hk,hc,dvd_refl _,by omega,hr,hs⟩
  simp only [differenceV,hx _ ha,hx _ hb]
  exact congrArg (· - _) (sum_congr rfl fun i hi => hx _ (hf a r he hr i (mem_range.mp hi)))

theorem scanCongr {A : Type} (x : A) (f g : ℕ → A → A) (n : ℕ)
    (h : ∀ i < n, ∀ a, f i a = g i a) : scan x f n = scan x g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem tableEq (hn : 2^32 ≤ N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hv : d ∣ D) (hw : spans N d D (localScale N d)) (hf : feeds N d (localScale N d) C)
    (w p : Bool) :
    nodeTable N d D (localScale N d) w p (extend N) C =
    nodeTable N d D (localScale N d) w p (tableReader N) C := by
  apply scanCongr
  intro i hi prev
  have hr : (i+1)*d ≤ N.sqrt := (Nat.mul_le_mul_right _ (show i+1 ≤ N.sqrt/d from hi)).trans
    (Nat.div_mul_le_self ..)
  have he : i*d+d = (i+1)*d := (Nat.succ_mul ..).symm
  have hs := hw _ hr (dvd_mul_left ..)
  rw [← parent hd hv,fullStart hd he (dvd_mul_left ..)] at hs
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  simp only [nodeRoll,deltaEq hm (le_max_left _ _) (scaleCap hn ht) hf he hr
    (Nat.div_mul_le_self (i*d) D) hs]

theorem banksEq (hn : 2^32 ≤ N) (w p : Bool) :
    nodeBanks (extend N) N w p = nodeBanks (tableReader N) N w p := by
  let L := balanced N
  have hl := Nat.le_of_dvd L.midPos L.divides
  have hm := Nat.le_of_dvd L.topPos L.divides'
  obtain ⟨_,ht,hu,_⟩ := levels N
  have a := tableEq hn L.pos (hl.trans hm) L.divides (spanChild L.midPos hu) (baseFeeds _ _ _) w p
  have b (T : Rows) := tableEq hn L.midPos hm L.divides' (spanChild L.topPos ht)
    (childFeeds hn (hl.trans hm) hu T) w p
  have c (T : Rows) := tableEq hn L.topPos le_rfl (dvd_zero _) (spanRoot N)
    (childFeeds hn hm ht T) w p
  simp only [nodeBanks,nodeAdvance,L] at a b c ⊢
  simp only [a,b,c]

def count (N n : ℕ) := readerCount (tableReader N) N n

theorem countCorrect {n : ℕ} (h : n ≤ N) : count N n = ((Geometry.rectangles n).card : ℤ) := by
  by_cases hn : 2^32 ≤ N
  · have hh := readerCorrect (extendPrecise hn) h
    have he : nodeAll (extend N) N = nodeAll (tableReader N) N := by
      simp only [nodeAll,both,banksEq hn]
    rw [readerCount,ite_eq_left hn,he] at hh
    rwa [count,readerCount,ite_eq_left hn]
  · rw [count,readerCount,ite_eq_right hn]
    exact routedCountCorrect h
end Rectangles.Analysis.Line.Nodal
