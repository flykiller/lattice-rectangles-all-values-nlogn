import FastPoleRound
import FastPoleTables

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online Finset
open TransferWidth (Fr Scalar)
open InterpWidth (packetW EndOK AnswerOK)
variable {L D n N s e a b c q : ℕ} {h : Fin n → Fin Nodal.orders} {p : Bool}
  {T : RowTables} {r : Row}

def storeLimit (L : ℕ) (h : Fin n → Fin Nodal.orders) (t : Series.Tables) :=
  seriesCap n h t.plain ≤ 2^(4*L) ∧ seriesCap n h t.weighted ≤ 2^(4*L)

theorem readColumn {t : Series.Store} (ht : seriesCap n h t ≤ 2^(4*L))
    (x : Series.Address) (i : Fin n) : Bounded (4*L) (Series.fetch t x (h i)) := by
  let v := Series.fetch t x ∘ h
  have hm : Interp.mass n v ≤ 2^(4*L) :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)).trans ((fetchCap n h t x).trans ht)
  rw [Interp.mass,Fin.sum_ofFn] at hm
  have hv := le_trans (single_le_sum (f:=fun j => (Series.vector (v j)).bound)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) hm
  exact ⟨scalarFromAbs ((Nat.le_add_right _ _).trans hv),
    scalarFromAbs ((Nat.le_add_left _ _).trans hv)⟩

theorem readTailValues {t : Series.Tables} (ht : storeLimit L h t) (x : Series.Address) :
    tailValues L h (Series.pair t x).data :=
  fun i => ⟨readColumn ht.1 x i,readColumn ht.2 x i⟩

structure PoleSetup (L N s n a b c : ℕ) : Prop where
  positive : 0 < N
  grid : s < Rectangles.Analysis.grid N
  room : 32 ≤ L
  prec : precision N + 1 ≤ L
  count : 0 < n
  orders : n ≤ 2^L
  rotation : a ≤ L
  row : b ≤ L
  center : c ≤ L

theorem fetchedPole (g : PoleSetup L N s n a b c) (hr : GoodRow N r)
    (hu : 0 < r.step) {t : Series.Tables} (ht : storeLimit L h t) (p : Bool) (d : ℕ) :
    poleInputs L N s d a b c p h (Interp.prepare n N a) r
      (Center.fetch (Center.init N (denominator N) c) N s (denominator N) r p d t).data := by
  have hl := g.room
  have hp := g.prec
  have he := eligible g.positive g.grid hr (by omega) hp
  let k := Series.request N s (denominator N) r
  have hk : k.atTerm ≤ N.sqrt := le_trans (b:=r.last) (min_le_left _ _) hr.2.2.1
  obtain ⟨hx,hy⟩ := poleWeights he hk p
  have hf := poleOffset he hr.2.2.1 hu
  have h1 := poleTail g.count hl (N:=N) (by omega) g.orders g.rotation g.row
    (oppositeBound hf) (readTailValues ht k.left)
  have h2 := poleTail g.count hl (N:=N) (by omega) g.orders g.rotation g.row
    hf (readTailValues ht k.right)
  exact ⟨hx,hy,h1,h2,
    poleInverse hl he hu g.rotation d,poleTerm hl he hr.2.2.1 g.center p d t⟩

structure PoleTables (L N c : ℕ) (h : Fin n → Fin Nodal.orders) (T : RowTables) : Prop where
  first : storeLimit L h T.first
  second : storeLimit L h T.second
  kernel : T.kernel = Center.init N (denominator N) c
  powers : T.powers = makePowers N n

theorem fetchedAnswer (g : PoleSetup L N s n a b c) (ht : PoleTables L N c h T)
    {j : Level.Job} (hj : inRange N j) (hu : proper j) (p : Bool) :
    AnswerOK n L (Interp.convertRow n h N s a b c p (Interp.prepare n N a)
      (execute N s n p T j).data) := by
  cases j with
  | empty | one => trivial
  | row r =>
    have hr : GoodRow N r := hj
    have hs : 0 < r.step := (show 0 < r.start ∧ 0 < r.step from hu).2
    have hl := g.room
    simp only [execute,getRow,ht.kernel]
    exact bothPoles (by omega) (fetchedPole g hr hs ht.first p 1) (fetchedPole g hr hs ht.second p 2)

theorem fetchedEnd (g : PoleSetup L N s n a b c) (ht : PoleTables L N c h T)
    {z : Option Bundle} (hz : orderedJobs N s e z) (hu : orderly N s e z) (p : Bool) :
    EndOK n L (Interp.convertSide n h N s a b c p (Interp.prepare n N a)
      (serve N s n e p T z).data) := by
  cases z with
  | none => trivial
  | some z =>
    rw [orderedJobs] at hz
    rw [orderly] at hu
    exact ⟨fetchedAnswer g ht hz.1 hu.1 p, fetchedAnswer g ht hz.2.1 hu.2.1 p,
      fetchedAnswer g ht hz.2.2.1 hu.2.2.1 p, fetchedAnswer g ht hz.2.2.2 hu.2.2.2 p⟩

theorem fetchedInput (g : PoleSetup L N s n a b c) (ht : PoleTables L N c h T)
    (hw : packetW n 1 * L ≤ D) {z : Option Bundle} (hz : orderedJobs N s e z)
    (hu : orderly N s e z) (p : Bool) (hb : ∀ t, z = some t → bundleInput D n q t) :
    beforeSingle D n q N (Interp.convertSide n h N s a b c p (Interp.prepare n N a)
      (serve N s n e p T z).data) := by
  have hl := g.room
  refine poleEnd ht.powers ((poleLinear n L (by omega)).trans hw) (servedRows hz n p T) ?_
    (fetchedEnd g ht hz hu p)
  cases z with
  | none => trivial
  | some z => exact hb z rfl


theorem poleEndpoints (hn : 2^32 ≤ N) (g : PoleSetup L N s n a b (coeffBits N+7+1))
    (ht : PoleTables L N (coeffBits N+7+1) h T) (hw : packetW n 1 * L ≤ D)
    (hd : 151*precision N ≤ D) {l r : ℕ} {x y : Option Bundle}
    (hx : orderedJobs N s r x) (hy : orderedJobs N s (l-1) y)
    (hu : orderly N s r x) (hv : orderly N s (l-1) y) (w p : Bool)
    (hb : ∀ t, x = some t → bundleInput D n q t)
    (hc : ∀ t, y = some t → bundleInput D n q t) :
    let rows := ((serve N s n r p T x).data,(serve N s n (l-1) p T y).data)
    let z := Interp.runWith n h N s a b (coeffBits N+7+1) p (Interp.prepare n N a) rows
    let u := Single.applyBoth N s N.sqrt (coeffBits N+7) w p (singleBank N) z
    endpointInput D n q N u.1 ∧ endpointInput D n q N u.2 := by
  intro rows z u
  exact singleBoth (x:=z) hn hd (fetchedInput g ht hw hx hu p hb)
    (fetchedInput g ht hw hy hv p hc) s w p

end Rectangles.Analysis.Digits.Fast.RegularCount
