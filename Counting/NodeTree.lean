import NodeRoll
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m u : ℕ} {w p : Bool} {T : Rows}

variable {R : Reader}
def nodeAdvance (R : Reader) (N u d D : ℕ) (w p : Bool) (T : Rows) :=
  nodeTable N d D (localScale N d) w p R (pickChild N u d T)

def nodeBanks (R : Reader) (N : ℕ) (w p : Bool) : Banks :=
  let L := balanced N
  let lo := nodeTable N L.leaf L.mid (localScale N L.leaf) w p R none
  let mi := nodeAdvance R N L.leaf L.mid L.top w p lo
  let hi := nodeAdvance R N L.mid L.top 0 w p mi
  ⟨hi,mi,lo⟩

theorem nodeAdvanceOK (hR : precise N R) (huv : leafM N ∣ d) (hn : 2^32 ≤ N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hu : u ∣ d) (hv : d ∣ D) (hw : spans N d D (localScale N d))
    (hl : d ≤ 2*rad N*u) (h : goodRows N u d w p T) :
    goodRows N d D w p (nodeAdvance R N u d D w p T) := by
  obtain ⟨xs,hx⟩ := h
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hk := (scaleCap hn ht).trans (capBound N)
  have hN : 2 ≤ N := by omega
  unfold nodeAdvance pickChild
  split
  · rename_i he
    have hp : 0 < localScale N u := (Nat.pos_of_dvd_of_pos hu hd).trans_le (le_max_right _ _)
    have hh := seedRows hN hd hu hp hk he.1 he.2
      (hl.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) hx
    exact ⟨_,nodeTableOK (C:=some (u,T)) hN hd hv hm hk hw huv hR hh⟩
  · exact ⟨_,nodeTableOK (C:=none) hN hd hv hm hk hw huv hR (seedBase N d _ w p)⟩

theorem nodeBanksOK (hR : precise N R) (hn : 2^32 ≤ N) (w p : Bool) :
    let L := balanced N
    let B := nodeBanks R N w p
    goodRows N L.leaf L.mid w p B.low ∧ goodRows N L.mid L.top w p B.mid ∧
      goodRows N L.top 0 w p B.high := by
  intro L B
  obtain ⟨_,ht,hm,_⟩ := levels N
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hl : goodRows N L.leaf L.mid w p B.low :=
    ⟨_,nodeTableOK (C:=none) (by omega : 2 ≤ N) L.pos L.divides
      (L.pos.trans_le (le_max_right _ _)) ((scaleCap hn (h1.trans h2)).trans (capBound N))
      (spanChild L.midPos hm) (dvd_refl _) hR (seedBase N L.leaf _ w p)⟩
  have hb : goodRows N L.mid L.top w p B.mid :=
    nodeAdvanceOK hR L.divides hn L.midPos h2 L.divides L.divides' (spanChild L.topPos ht) hm hl
  exact ⟨hl,hb,nodeAdvanceOK hR (L.divides.trans L.divides') hn L.topPos le_rfl L.divides' (dvd_zero _) (spanRoot N) ht hb⟩

end Rectangles.Analysis.Line
