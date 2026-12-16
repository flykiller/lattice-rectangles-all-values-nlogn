import FastIndexOffset

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s d D e : ℕ} 

open Line Line.Fixed Level Transfer Safe

structure AddressOK (N s d e : ℕ) (H : Index) (T : BankZ) : Prop where
  planRow : blockRow d e - 1 < H.size
  planCol : blockColumn N s d < (H.getD (blockRow d e - 1) #[]).size
  layerRow : blockRow d e < T.size
  layerCol : blockColumn N s d < (T.getD (blockRow d e) #[]).size
  offset : blockOffset N s d e < Line.localSlots N d
  span : Line.localSlots N d ≤ 131072*N

theorem builtAddress (hn : 2^32 ≤ N) (hs : s < grid N) (hd : (balanced N).leaf ≤ d)
    (ha : enabled d D e) (hr : e ≤ N.sqrt)
    (V : Box.Store) (A : ℕ → Weights) (b k : ℕ) (u p : Bool) (R : ReadZ) (C : ChildZ) :
    AddressOK N s d e (Level.index N d D V) (Level.stage A b k N d D u p R C) := by
  have hp := (balanced N).pos.trans_le hd
  obtain ⟨hl,hu⟩ := enabledRow ha hr
  obtain ⟨hv,ht⟩ := Level.indexSize N d D V
  obtain ⟨hb,_,hc⟩ := stageSizes A b k N d D u p R C
  have hi : blockRow d e-1 < (Level.index N d D V).size := by omega
  have hj := columnLt hn hs hp
  refine ⟨hi,?_,by omega,?_,offsetLt hn hs hp ha hr,Line.localSlotsBound hn hd⟩
  · rw [ht _ hi]; exact hj
  · have hh := hc (blockRow d e - 1) (by omega)
    rw [Nat.sub_add_cancel hl] at hh
    exact hj.trans_eq hh.symm

/-- Mathematical description of a linear layout. Division and remainder here
    describe the stored entries. A lookup needs only the forward offset. -/
def entryAt (N d : ℕ) (H : Index) (T : BankZ) (i : ℕ) : Level.Plan × Pile :=
  let z := Level.slots N d
  let row := i/z
  let col := i%z
  (((H.getD row #[]).getD col (.flat .empty)),(T.getD (row+1) #[]).getD col [])

theorem entryAtEq (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ha : enabled d D e) (hr : e ≤ N.sqrt) (H : Index) (T : BankZ) :
    entryAt N d H T (blockOffset N s d e) =
      ((H.getD (blockRow d e-1) #[]).getD (blockColumn N s d) (.flat .empty),
        (T.getD (blockRow d e) #[]).getD (blockColumn N s d) []) := by
  have hj := columnLt hn hs hd
  have hp := (enabledRow ha hr).1
  have hz : 0 < Level.slots N d := (Nat.zero_le _).trans_lt hj
  have hr' : blockOffset N s d e / Level.slots N d = blockRow d e - 1 := by
    rw [blockOffset,add_comm,Nat.add_mul_div_right _ _ hz,Nat.div_eq_of_lt hj,zero_add]
  have hc : blockOffset N s d e % Level.slots N d = blockColumn N s d := by
    rw [blockOffset,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  simp only [entryAt,hr',hc,Nat.sub_add_cancel hp]

theorem selectedEntry (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (hr : e ≤ N.sqrt) (V : Box.Store) (H : Index) (T : BankZ) (D : ℕ) :
    (Level.access N V H T s d D (floorBlock d e)).data =
      if floorBlock d e / D * D = floorBlock d e then none
      else
        let z := entryAt N d H T (blockOffset N s d e)
        some ⟨z.2,(Level.gather N V s (denominator N) z.1).data⟩ := by
  rw [Level.access]
  split
  · rfl
  · rename_i h
    rw [entryAtEq hn hs hd (show enabled d D e from h) hr,floorRow hd]
    rfl


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
