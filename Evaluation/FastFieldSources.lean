import FastFieldFrameBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open TransferWidth (Fr)
open Online (chartSize)
variable {L n q a b k c e N s l r B A : ℕ} {u U : Vector VecZ n} {v : Fin n → VecZ}
  {z Z : VecZ} {inv : Ball} {w p : Bool} {T : Fields.Bank}

def packetWidth (n L : ℕ) := rowWidth n L L + inputWidth n L + 95*L

-- Only bounds on the prepared inputs. No assumptions on partial sums or results.
structure PacketSource (L n q N s k b B a A c : ℕ) (z Z : VecZ) (v : Fin n → VecZ)
    (u U : Vector VecZ n) (inv : Ball) : Prop where
  grid : CoordData L N s
  rows : Tables L n a c z v u
  fields : Tables L n A c Z v U
  reciprocal : Fits L inv
  degree : q ≤ L
  far : k ≤ L
  leaf : b ≤ L
  box : B ≤ L

def smallInput (L n q : ℕ) : Option SmallPart → Prop
  | none => True
  | some t => Bounded L t.value ∧ match t.near with
      | .flat _ => True
      | .box C V _ =>
        chartSize C ≤ 2^L ∧ 0 < C.s.A ∧ C.s.a*C.k - C.j*C.s.b ≠ 0 ∧
        (∀ l : Fin 3, ∀ e : Fin 2, ∀ i < q, ∀ j ≤ i, Bounded L (poleAt V l.val e.val i j)) ∧
        (∀ l : Fin 3, ∀ i < n, ∀ j ≤ i, ∀ r ≤ j, Bounded L (regularAt V l.val i j r))

def endpointInput (L n q N : ℕ) : Single.Output → Prop
  | none => True
  | some (t,f,g,h,j) =>
    smallInput L n q t.high ∧ smallInput L n q t.mid ∧ smallInput L n q t.low ∧
    (∀ i < n, ∀ r ≤ i, Bounded L (item t.tail i r).1 ∧ Bounded L (item t.tail i r).2) ∧
    DoneData L L n N f ∧ DoneData L L n N g ∧ DoneData L L n N h ∧ DoneData L L n N j

def fieldBank (n N A c : ℕ) (Z : VecZ) (v : Fin n → VecZ) (U : Vector VecZ n) (inv : Ball) :
    Fields.Bank := ⟨bank n N A c Z v U,inv⟩

namespace PacketSource

variable (h : PacketSource L n q N s k b B a A c z Z v u U inv)
include h

theorem near {t : Option SmallPart} (ht : smallInput L n q t) (p : Bool) :
    NearData (packetWidth n L) n q N s B p (fieldBank n N A c Z v U inv) (Parts.boxes t) := by
  cases t with
  | none => trivial
  | some t =>
    rcases t with ⟨z',near⟩
    cases near with
    | flat => trivial
    | box C V tips =>
      obtain ⟨_,hc,ha,hd,hp,hr⟩ := ht
      have hh := h.grid.room
      have hm : 95*L ≤ packetWidth n L := Nat.le_add_left _ _
      have hn := h.fields.count
      have hg := h.fields.bits
      have hu := h.fields.sampleBits
      have hz := CoordData.axisNonzero N s ha (by
        by_cases hx : C.s.a = 0
        · exact Or.inr fun hj => hd (by rw [hx,hj]; ring)
        · exact Or.inl hx)
      have hs : Fr L (fieldBank n N A c Z v U inv).poly.scale :=
        ratioBound h.fields.scale (by decide : 0 < 1) (Nat.one_le_two_pow (n:=0)) (by omega)
      have hf := h.grid.frame hc hz hs h.reciprocal
      have hB := h.box
      have hq := h.degree
      refine ⟨⟨by omega, by omega, by omega, hf.1.up (by omega), hf.2.1.up (by omega),
        hf.2.2.1.up (by omega),hf.2.2.2.up (by omega),?_,?_,?_⟩,?_⟩
      · intro i hi
        have hR : Short.radius N ≤ 2^L := by simpa using absNat h.grid.rad
        have he : inputWidth n L ≤ packetWidth n L := by unfold packetWidth; omega
        simp only [fieldBank,bank,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
          dite_eq_left hi,Option.getD_some]
        exact (coefficient hn hg hu hR h.fields.samples h.fields.roots ⟨i,hi⟩).up (by omega)
      · exact fun l e i hi j hj => (hp l e i hi j hj).up (by omega)
      · exact fun l i hi j hj r hr' => (hr l i hi j hj r hr').up (by omega)
      · exact fun i => (h.grid.weights hc p i).up (by omega)

theorem farEntry {t : Option SmallPart} (ht : smallInput L n q t) :
    Fr (packetWidth n L + 1) (Parts.far N k t) := by
  have hw : 95*L ≤ packetWidth n L := Nat.le_add_left _ _
  have hk := h.far
  apply farBound (k:=L) (gridFits h.grid.prec) (by omega)
  intro x hx
  subst t
  exact ht.1.up (by omega)

omit h in
theorem done {x : Single.Done} (hx : DoneData L L n N x) :
    DoneData (packetWidth n L+1) L n N x := by
  cases x with
  | scalar f =>
    have hw : 95*L ≤ packetWidth n L := Nat.le_add_left _ _
    exact Fr.up (x:=f) hx (by omega)
  | row => exact hx

theorem side {x : Single.Output} (hx : endpointInput L n q N x) (he : e ≤ N.sqrt) (w p : Bool) :
    SideData (packetWidth n L+1) L n N s k e b x ∧
    Remaining (packetWidth n L) n q N s B p (fieldBank n N A c Z v U inv)
      (Parts.side n N s k e b w p (bank n N a c z v u) x) := by
  match x with
  | none => exact ⟨trivial,trivial,trivial,trivial⟩
  | some (r,f,g,m,t) =>
    rw [endpointInput] at hx
    obtain ⟨ha,hb,hc,hd,hf,hg,hm,ht⟩ := hx
    have hw : 95*L ≤ packetWidth n L := Nat.le_add_left _ _
    have hn := h.rows.count
    have hl := h.leaf
    refine ⟨⟨h.farEntry ha,h.farEntry hb,h.farEntry hc,h.grid.leaf (by omega) (by omega) (by omega) he ?_,
      done hf,done hg,done hm,done ht⟩,h.near ha p,h.near hb p,h.near hc p⟩
    intro i hi j hj
    exact ⟨(hd i hi j hj).1.up (by omega),(hd i hi j hj).2.up (by omega)⟩

theorem interval {x : Single.Output × Single.Output} (hx : endpointInput L n q N x.1)
    (hy : endpointInput L n q N x.2) (hl : l ≤ r) (hr : r ≤ N.sqrt) (w p : Bool) :
    IntervalData (packetWidth n L) L L n q N s k l r b B a c w p z v u
      (fieldBank n N A c Z v U inv) x := by
  have f := h.side hx hr w p
  have g := h.side hy (by omega : l-1 ≤ N.sqrt) w p
  exact ⟨⟨h.grid.pos,h.grid.sample,h.grid.room,h.grid.prec,h.rows,by unfold packetWidth; omega⟩,
    f.1,g.1,f.2,g.2⟩

end PacketSource
#print axioms PacketSource.interval
end Rectangles.Analysis.Digits.Fast.RegularCount
