import FastIntervalInputs

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level Online
open InterpWidth (packetW EndOK)
open TransferWidth (Fr)
variable {L D B M N n s q e l r a b c : ℕ} {S : Single.Bank} {A : PreparedZ} {T : RowTables}
  {h : Fin n → Fin Nodal.orders} {p : Bool}

-- The optimized implementation reads a split phase and a separate radius.
-- Its table need only satisfy the bound on the actual one-point terms.
def termLimit (M N s : ℕ) (S : Single.Bank) : Prop :=
  ∀ i ≤ N.sqrt, ∀ w p, Fr M (Single.term N s N.sqrt (coeffBits N+7) i w p S)

theorem termLimit.answer (hs : termLimit M N s S)
    {x : Interp.Answer} (hx : answerInput M n N x) (w p : Bool) :
    DoneData M M n N (Single.finish N s N.sqrt (coeffBits N+7) w p S x) := by
  cases x with
  | empty => exact (fitsNat (Nat.zero_le (2^M))).frac
  | one j => exact hs j hx w p
  | row => exact hx

theorem termLimit.endpoint (hs : termLimit M N s S)
    {x : Interp.Output} (hx : beforeSingle M n q N x) (w p : Bool) :
    endpointInput M n q N (Single.convert N s N.sqrt (coeffBits N+7) w p S x) := by
  match x with
  | none => trivial
  | some (t,f,g,h,j) =>
    rw [beforeSingle] at hx
    obtain ⟨⟨ha,hb,hc,hd⟩,hf,hg,hh,hj⟩ := hx
    exact ⟨ha,hb,hc,hd,hs.answer hf w p,hs.answer hg w p,hs.answer hh w p,hs.answer hj w p⟩

theorem serveInput {x : Option Pieces} (hx : prefixOK L D B M n q N s e x)
    (hl : 32 ≤ L) (hp : precision N + 1 ≤ L) (hm : 191*L+2 ≤ M)
    (hd : D + 1 ≤ M) (hb : B ≤ M) (T : RowTables) (p : Bool) :
    let z := (serve N s n e p T (packedEnd n q N s e x)).data
    fromSide N s n p T z ∧ bundleAt M n q z := by
  have hh := packedReady hl hp hm hd hb hx.1 s q
  refine ⟨servedRows hx.2.1 n p T, ?_⟩
  generalize packedEnd n q N s e x = y at hh ⊢
  cases y with
  | none => trivial
  | some y => exact hh y rfl

theorem checkedEndpoints (hr : r ≤ N.sqrt) (ht : T.powers = makePowers N n)
    (hl : 32 ≤ L) (hp : precision N + 1 ≤ L) (hw : packetW n L ≤ M)
    (hm : 191*L+2 ≤ M) (hd : D + 1 ≤ M) (hb : B ≤ M)
    (ha : ∀ i ≤ N.sqrt, prefixOK L D B M n q N s i (readPrefix N s A i).data)
    (hs : termLimit M N s S) (w p : Bool) (a b c : ℕ) (v : Interp.Bank n)
    (h : Fin n → Fin Nodal.orders) :
    let rows := (sampleInterval N s q n p A T l r).data
    let z := Interp.runWith n h N s a b c p v rows
    let u := Single.applyBoth N s N.sqrt (coeffBits N+7) w p S z
    EndOK n L z.1 → EndOK n L z.2 → endpointInput M n q N u.1 ∧ endpointInput M n q N u.2 := by
  intro rows z u h₁ h₂
  obtain ⟨hx,hy⟩ := queryEnds (l:=l) hr ha
  obtain ⟨hx',hb'⟩ := serveInput hx hl hp hm hd hb T p
  obtain ⟨hy',hc'⟩ := serveInput hy hl hp hm hd hb T p
  exact ⟨hs.endpoint (poleEnd ht hw hx' hb' h₁) w p,
    hs.endpoint (poleEnd ht hw hy' hc' h₂) w p⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
