import FastFarInputs
import FastReaderCore

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online
open InterpWidth (packetW)
variable {L D B M N n s q e l r a b : ℕ} {A : PreparedZ} {T : RowTables}
  {h : Fin n → Fin Nodal.orders}

def prefixOK (L D B M n q N s e : ℕ) (x : Option Pieces) : Prop :=
  piecesReady L D B M n N e x ∧ orderedJobs N s e (packedEnd n q N s e x) ∧
  orderly N s e (packedEnd n q N s e x)

theorem noPrefix : prefixOK L D B M n q N s e none := ⟨trivial,trivial,trivial⟩

theorem queryEnds (hr : r ≤ N.sqrt)
    (hp : ∀ i ≤ N.sqrt, prefixOK L D B M n q N s i (readPrefix N s A i).data) :
    let x := (Level.query N s A l r).data
    prefixOK L D B M n q N s r x.1 ∧ prefixOK L D B M n q N s (l-1) x.2 := by
  unfold Level.query
  split
  · exact ⟨hp r hr,hp (l-1) (by omega)⟩
  · exact ⟨noPrefix,noPrefix⟩

theorem emptySample (hl : r < l) (A : PreparedZ) (T : RowTables) (n q N s : ℕ) (p : Bool) :
    (sampleInterval N s q n p A T l r).data = (none,none) := by
  simp only [sampleInterval,readInterval,withLeaves,extractRange,Level.query,ite_eq_right
    (not_le.mpr hl),finish,narrow,emit,serve]

theorem sampledEndpoints (hn : 2^32 ≤ N) (hr : r ≤ N.sqrt)
    (g : PoleSetup L N s n a b (coeffBits N+7+1)) (ht : PoleTables L N (coeffBits N+7+1) h T)
    (hw : packetW n 1 * L ≤ M) (hd : 151*precision N ≤ M)
    (hm : 191*L+2 ≤ M) (hs : D + 1 ≤ M) (hb : B ≤ M)
    (hp : ∀ i ≤ N.sqrt, prefixOK L D B M n q N s i (readPrefix N s A i).data) (w p : Bool) :
    let rows := (sampleInterval N s q n p A T l r).data
    let z := Interp.runWith n h N s a b (coeffBits N+7+1) p (Interp.prepare n N a) rows
    let u := Single.applyBoth N s N.sqrt (coeffBits N+7) w p (singleBank N) z
    endpointInput M n q N u.1 ∧ endpointInput M n q N u.2 := by
  have H := queryEnds (l:=l) hr hp
  obtain ⟨⟨hx,hj,hu⟩,hy,hk,hv⟩ := H
  exact poleEndpoints hn g ht hw hd hj hk hu hv w p
    (packedReady g.room g.prec hm hs hb hx s q) (packedReady g.room g.prec hm hs hb hy s q)

end Rectangles.Analysis.Digits.Fast.RegularCount
