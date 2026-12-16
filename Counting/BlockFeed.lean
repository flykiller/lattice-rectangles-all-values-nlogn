import BlockDelta
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d m D a r t : ℕ} {w p : Bool}

theorem clusterSame (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N t m = cellNumber N s m)
    (l r : ℕ) : cluster N t m l r = cluster N s m l r := by
  have hh := sameMiddle hn hm he
  have hc : tileChart N t m l r = tileChart N s m l r := by simp only [tileChart,hh]
  by_cases hf : flatTile N s m l r
  · have ht : flatTile N t m l r := by simpa only [flatTile,hc] using hf
    rw [cluster,cluster,ite_eq_left ht,ite_eq_left hf,rest,rest,sameKept hh]
  · have ht : ¬flatTile N t m l r := by simpa only [flatTile,hc] using hf
    rw [cluster,cluster,ite_eq_right ht,ite_eq_right hf,hc]

theorem correctionSame (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N t m = cellNumber N s m)
    (w p : Bool) (S T : Finset ℕ) : correction N t m w p S T = correction N s m w p S T := by
  have hc : Far.cell N t (uniformPlan N m).J w = Far.cell N s (uniformPlan N m).J w := by
    funext j; simp only [Far.cell,offsetB,← middleEq,sameMiddle hn hm he]
  simp only [correction,nodeValues,hc]

abbrev Supply := ℕ → ℕ → ℕ → Stack × Finset ℕ
abbrev Rows := Array (Array Stack)
def seedOK (N d m : ℕ) (w p : Bool) (xs : List ℕ) (F : Supply) :=
  ∀ s t a r, s < grid N → cellNumber N t m = cellNumber N s m → a+d = r → r ≤ N.sqrt →
    d ∣ r →
    let z := F t a r
    z.1.map Prod.fst = xs ∧ z.2 ⊆ Ioc a r ∧
    (∀ l, cut N s m l a r ⊆ z.2) ∧
    accurate N s w p (Ioc a r \ z.2) z.1

def fromBase : Supply := fun _ a r => ([],Ioc a r)
theorem seedBase (N d m : ℕ) (w p : Bool) : seedOK N d m w p [] fromBase := by
  intro s t a r _ _ _ _ _
  dsimp only [fromBase]
  rw [sdiff_self]
  exact ⟨rfl,Subset.rfl,fun _ => inter_subset_right,accEmpty ..⟩

def rowOK (N d D m : ℕ) (w p : Bool) (xs : List ℕ) (T : Rows) :=
  ∀ s b, s < grid N → 0 < b → b ≤ N.sqrt → d ∣ b →
    let A := (T.getD (b/d) #[]).getD (cellNumber N s m) []
    A.map Prod.fst = xs ∧ accurate N s w p (outside N s m (start D b) b) A

def fromRows (N u k : ℕ) (T : Rows) : Supply := fun t a r =>
  ((T.getD (r/u) #[]).getD (cellNumber N t k) [],cluster N t k a r)

theorem fullStart (hd : 0 < d) (he : a+d = r) (hv : d ∣ r) : start d r = a := by
  have hh : d ∣ a := (Nat.dvd_add_iff_left (dvd_refl d)).mpr (by rw [he]; exact hv)
  unfold start
  rw [← he,Nat.add_sub_assoc (by omega : 1 ≤ d),Nat.add_div_of_dvd_right hh,
    Nat.div_eq_of_lt (by omega : d-1 < d),add_zero,Nat.div_mul_cancel hh]

theorem seedRows {u k : ℕ} {xs : List ℕ} {T : Rows} (hN : 2 ≤ N)
    (hd : 0 < d) (hu : u ∣ d) (hk : 0 < k) (hm : m ≤ 2*N.sqrt)
    (hv : k ∣ m) (hsep : 40*k ≤ m) (hlen : d ≤ 2*rad N*k)
    (h : rowOK N u d k w p xs T) : seedOK N d m w p xs (fromRows N u k T) := by
  intro s t a r hs ht he hr ha
  have hc := addressCoarse (by omega : 0 < m) hv ht
  have hx := clusterSame hN hk hc a r
  have hb := h s r hs (by omega) hr (hu.trans ha)
  dsimp only [fromRows]
  rw [hc,hx]
  rw [fullStart hd he ha] at hb
  exact ⟨hb.1,clusterWithin,fun l => clusterNest hN hk hsep hm hr (by omega) s l,hb.2⟩

end Rectangles.Analysis.Line
