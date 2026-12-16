import FastTableCore
import LeafBudget
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
structure Shelf where
  tips : Array Tips
  coeffs : Array (Array (Array ℂ × Array ℂ))

def fillShelf (N : ℕ) (w : Bool) (k : LeafKey) : Shelf :=
  ⟨tipsTable N k, Array.ofFn fun d : Fin 94 =>
    Array.ofFn fun j : Fin (d.val+1) =>
      (leafColumn N k w false d j,leafColumn N k w true d j)⟩

def axisRead {A : Type} (r : ℕ) (T : Array A) (a : A) (i : ℤ) := T.getD (i+r).toNat a

theorem axisExact {A : Type} {r : ℕ} (f : ℤ → A) (a : A) {i : ℤ} (h : i ∈ axisZ r) :
    axisRead r (axisStore r f) a i = f i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  have he : (i+r).toNat < 2*r+1 := by omega
  simp [axisRead,axisStore,Array.getD_eq_getD_getElem?,he,max_eq_left (by omega : 0 ≤ i+(r:ℤ))]

abbrev Cabinet := Array (Array (Array Shelf))
def fillCache (N : ℕ) (w : Bool) : Cabinet :=
  axisStore (8193*rad N^3) fun a =>
  axisStore 16385 fun b =>
  axisStore (16385*rad N^5) fun c =>
  fillShelf N w ((a,b),(c,(leafDigit N (leafB N 0)).2))

def lookupShelf (N : ℕ) (T : Cabinet) (k : LeafKey) : Shelf :=
  let U := axisRead (8193*rad N^3) T #[] k.1.1
  let V := axisRead 16385 U #[] k.1.2
  axisRead (16385*rad N^5) V ⟨#[],#[]⟩ k.2.1

theorem lookupShelfEq (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℕ) (w : Bool) :
    lookupShelf N (fillCache N w) (leafKey N s l) = fillShelf N w (leafKey N s l) := by
  have h := leafKeyFits hn hl s
  simp only [leafKeys,mem_product,mem_singleton] at h
  simp only [lookupShelf,fillCache,axisExact _ _ h.1.1,axisExact _ _ h.1.2,axisExact _ _ h.2.1,← h.2.2]

def shelfFar (N s l n : ℕ) (p : Bool) (T : Shelf) :=
  let x := displace N (leafA N s l)
  let y := displace N (leafB N s)
  ∑ d ∈ range 94, ∑ j ∈ range (d+1),
    let C := (T.coeffs.getD d #[]).getD j (#[],#[])
    x^j*y^(d-j)*d.choose j * (wt N p l * C.1.getD n 0 +
      (if p then 1/(N.sqrt:ℂ) else 0)*C.2.getD n 0)

def shelfRead (N s l n : ℕ) (w p : Bool) (T : Shelf) :=
  (match T.tips.getD n Tips.empty with
  | .empty => 0
  | .one a => targetRow N s w p (l+a)
  | .many a b c => arrayRow N s w p (extract (angle N s) (l+a) (l+b) (l+c))) +
  shelfFar N s l n p T

theorem shelfReadEq (N s l n : ℕ) (w p : Bool) :
    shelfRead N s l n w p (fillShelf N w (leafKey N s l)) = leafRead N s l n w p := by
  unfold shelfRead leafRead
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro j hj
  dsimp only [fillShelf]
  rw [tabGet _ _ (mem_range.mp hd)]
  dsimp only
  rw [tabGet _ _ (mem_range.mp hj)]

def cacheTail (N s : ℕ) (w p : Bool) (T : Cabinet) (e : ℕ) :=
  let a := start (leafM N) e
  shelfRead N s a (e-a) w p (lookupShelf N T (leafKey N s a))

theorem cacheTailEq (hn : 2^32 ≤ N) {e : ℕ} (he : e ≤ N.sqrt) (s : ℕ) (w p : Bool) :
    cacheTail N s w p (fillCache N w) e = leafTail N s w p e := by
  simp only [cacheTail,leafTail,ite_eq_left he,lookupShelfEq hn ((startLe (leafM N) e).trans he),shelfReadEq]

end Rectangles.Analysis.Line
