import FastRegRowBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Interp (Ball)
open TransferWidth (Scalar)
variable {L D E : ℕ} {a b : Ball}

/-- Products for the magnitude/error part of the very same operation.
    Addition propagates caps by addition. Multiplication computes (3*a.cap)*b.cap. -/
def Op.capPairs (op : Op) (a b : Ball) : List (ℤ × ℤ) :=
  match op with
  | .plus => []
  | .product => [(3, a.cap), (3*(a.cap:ℤ), b.cap)]

theorem capFits (op : Op) (ha : Fits D a) (hb : Fits E b) :
    ∀ p ∈ op.capPairs a b, PairFits (D+E+2) p := by
  intro p hp
  cases op with
  | plus => simp [Op.capPairs] at hp
  | product =>
    have hh : Scalar 2 3 := by unfold Scalar CyclicRow.Width.Small; decide
    have hu := scalarNat ha.cap
    have hv := scalarNat hb.cap
    have h3 := hh.prod hu
    simp only [Op.capPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨hh.up (by omega), hu.up (by omega), h3.up (by omega)⟩
    · exact ⟨h3.up (by omega), hv.up (by omega), (h3.prod hv).up (by omega)⟩

namespace Expr

def products : Expr → List (ℤ × ℤ)
  | input _ => []
  | node op l r => l.products ++ r.products ++ op.pairs l.run r.run ++ op.capPairs l.run r.run

theorem productCount (e : Expr) : e.products.length ≤ 7 * e.work := by
  induction e with
  | input => simp [products,work]
  | node op l r hl hr =>
    cases op <;> simp only [products,work,List.length_append,Op.pairs,Op.capPairs,
      List.length_cons,List.length_nil] <;> omega

theorem productsFit {e : Expr} (h : e.Inputs L) :
    ∀ p ∈ e.products, PairFits (width L e.work) p := by
  induction e with
  | input => simp [products]
  | node op l r hl hr =>
    rw [Inputs] at h
    have ha := (bound h.1).1.result
    have hb := (bound h.2).1.result
    have he : width L (l.work + r.work + 1) = width L l.work + width L r.work + 2 := by
      unfold width
      ring
    rw [work, he, products]
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · rcases List.mem_append.mp hp with hp|hp
      · rcases List.mem_append.mp hp with hp|hp
        · exact (hl h.1 _ hp).up (by omega)
        · exact (hr h.2 _ hp).up (by omega)
      · exact pairsFit op ha hb p hp
    · exact capFits op ha hb p hp

end Expr

def ops (o : Op) (a b : Ball) := o.pairs a b ++ o.capPairs a b

theorem opSafe (o : Op) (ha : Fits D a) (hb : Fits E b) :
    ∀ p ∈ ops o a b, PairFits (D+E+2) p := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact pairsFit o ha hb p hp
  · exact capFits o ha hb p hp

theorem opCount (o : Op) (a b : Ball) : (ops o a b).length ≤ 7 := by
  cases o <;> simp [ops,Op.pairs,Op.capPairs]

theorem productBound {n : ℕ} {data : Array Ball} {v : Array ℕ} {x y u t : Ball}
    (h : Ready L n data v x y u t) :
    let e := Expr.loop n data v x y u t
    e.run = Regular.series n data v x y u t ∧
    e.products.length ≤ 7 * outer n ∧
    (∀ p ∈ e.products, PairFits (seriesWidth n L) p) := by
  have hh := Expr.productsFit (Expr.inputs h)
  have hc := Expr.productCount (Expr.loop n data v x y u t)
  rw [Expr.loop_work] at hc hh
  exact ⟨Expr.loop_run .., hc, hh⟩

#print axioms productBound
end Rectangles.Analysis.Digits.Fast.RegularCount
