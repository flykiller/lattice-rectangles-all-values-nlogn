import FastTensor
namespace Rectangles.Analysis.Digits.Fast.Machine.Mixed
open Poles Blue Tensor
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- res:transform, 1944-1948. The first coordinate is the most significant.
structure Radices (α : Type) where
  shape : Shape
  code : α ≃ Ix shape

def Radices.dims {α : Type} (r : Radices α) := r.shape.dims

variable {e p : ℕ}

def cyclicCode (t : Chart e) (h : Valid t) : U e ≃ Fin t.n where
  toFun u := ⟨address t u,(h.right u).1⟩
  invFun i := t.a^i.val
  left_inv u := (h.right u).2
  right_inv i := by
    apply Fin.ext
    apply h.cycle.unique (Finset.mem_range.mpr (h.right (t.a^i.val)).1)
      (Finset.mem_range.mpr i.isLt)
    exact (h.right (t.a^i.val)).2

def pairCode (t : Layout e) (h : LayoutOK t) : U e ≃ Bool × Fin t.n where
  toFun u := ((slot t u).1,⟨(slot t u).2,(h.right u).1⟩)
  invFun p := point t (p.1,p.2.val)
  left_inv u := (h.right u).2
  right_inv p := by
    let q := (p.1,p.2.val)
    have he : slot t (point t q) = q :=
      h.chart.unique (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (h.right (point t q)).1⟩)
        (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr p.2.isLt⟩)
        (h.right (point t q)).2
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (Fin.ext h₂)

def oneAxis (t : Chart e) (h : Valid t) : Radices (U e) :=
  ⟨.axis t.n,cyclicCode t h⟩

def twoAxes (t : Layout e) (h : LayoutOK t) : Radices (U e) :=
  ⟨.both (.axis 2) (.axis t.n),(pairCode t h).trans ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans
    finProdFinEquiv)⟩

def binary : (k : ℕ) → Radices (U (2^(k+1)))
  | 0 => oneAxis (candidate 1 1) (checked (by decide) (by decide))
  | 1 => oneAxis (candidate 2 (-1)) (checked (by decide) (by decide))
  | k+2 =>
    twoAxes (makeLayout (BinaryAxis.len k) (-1) (BinaryAxis.five k))
      (makeOK (by positivity) (BinaryAxis.chart k))

def primeAxes (hp : p.Prime) (k : ℕ) : Radices (U (p^(k+1))) :=
  if h : p = 2 then h.symm ▸ binary k else
    let he := pow_pos hp.pos (k+1)
    oneAxis (cycleTable _ (OddAxis.generator p k))
      (cycleTableOK he (fullOrder he (OddAxis.generatorOrder hp (hp.odd_of_ne_two h) k)))

def factor (e p : ℕ) (h : p ∈ CRT.bases e) : Radices (U (CRT.power e p)) :=
  let hp := CRT.primePower h
  have he : e.factorization p-1+1 = e.factorization p := Nat.sub_add_cancel hp.2.1
  Eq.mp (congrArg (fun k => Radices (U (p^k))) he) (primeAxes hp.1 (e.factorization p-1))

abbrev Tuple (e : ℕ) (l : List ℕ) := (i : {p // p ∈ l}) → U (CRT.power e i.val)

def headTail (e p : ℕ) (l : List ℕ) (h : p ∉ l) :
    Tuple e (p::l) ≃ U (CRT.power e p) × Tuple e l where
  toFun f := (f ⟨p,List.mem_cons_self⟩, fun i => f ⟨i.val,List.mem_cons_of_mem _ i.property⟩)
  invFun y i :=
    if hi : i.val = p then hi.symm ▸ y.1
    else y.2 ⟨i.val,(List.mem_cons.mp i.property).resolve_left hi⟩
  left_inv f := by
    funext i
    obtain ⟨i,hi⟩ := i
    by_cases he : i = p
    · subst i; simp
    · simp [he]
  right_inv y := by
    apply Prod.ext
    · simp
    · funext i
      have hi : i.val ≠ p := fun he => h (he ▸ i.property)
      simp [hi]

def singletonCode (e : ℕ) : Radices (Tuple e []) :=
  ⟨.one,⟨fun _ => ⟨0,by decide⟩, fun _ i => False.elim (List.not_mem_nil i.property),
    fun _ => by funext i; exact False.elim (List.not_mem_nil i.property),
    fun i => by apply Fin.ext; have h : i.val < 1 := i.isLt; dsimp; omega⟩⟩

def together (e : ℕ) : (l : List ℕ) → l.Nodup → (∀ p ∈ l, p ∈ CRT.bases e) →
    Radices (Tuple e l)
  | [],_,_ => singletonCode e
  | p :: l,hn,hs =>
    let a := factor e p (hs p List.mem_cons_self)
    let b := together e l (List.nodup_cons.mp hn).2 (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    ⟨.both a.shape b.shape,(headTail e p l (List.nodup_cons.mp hn).1).trans
      ((Equiv.prodCongr a.code b.code).trans
        finProdFinEquiv)⟩

def radix (he : 0 < e) : Radices (U e) :=
  let t := together e (CRT.bases e) (List.nodup_dedup _) (fun _ h => h)
  ⟨t.shape,(CRT.encode he).toEquiv.trans t.code⟩

theorem sizeEq (he : 0 < e) (r : Radices (U e)) : r.shape.size = e.totient := by
  let : NeZero e := ⟨he.ne'⟩
  have hc := Fintype.card_congr r.code
  rw [ZMod.card_units_eq_totient,Fintype.card_fin] at hc
  exact hc.symm

end Rectangles.Analysis.Digits.Fast.Machine.Mixed
