import FastReaderCore
import FastBlockCaps
import FastIntervalInputs

namespace Rectangles.Analysis.Digits.Fast
namespace Online
def pairCap (z : Box.Block × Box.Block) := max (blockCap z.1) (blockCap z.2)
def pageCap (v : Box.PageZ) := square (square (square pairCap)) v.pages
def boxCap (t : Box.Store) := square pageCap t

end Online
namespace RegularCount
open Line Line.Fixed Level Online
open TransferWidth (PileOK)
variable {L D B M N n s q e d u : ℕ} {A : PreparedZ} {T : Box.Store}

theorem planeLimit {α : Type} {f : α → ℕ} {z : α} (hz : f z = 0)
    (N : ℕ) (t : Series.Counted (Build.Plane α)) (k : VecZ) :
    f (Level.plane N t k z).data ≤ Online.square f t.data := by
  unfold Level.plane
  exact sqGet hz t.data _ _

theorem fetchLimit (A : ℕ) (v : Series.Counted Box.Rows) (code : OrderCode) :
    blockCap (fetchC A v code).data ≤ Online.square pairCap v.data := by
  have H := sqGet (f:=pairCap) (a:=(Box.empty,Box.empty)) rfl v.data
    (code.1.1-1).toNat (code.1.2+((A+1:ℕ):ℤ)).toNat
  unfold fetchC
  cases h : code.2
  · simp only [Bool.false_eq_true,ite_false]
    exact (le_max_left _ _).trans H
  · simp only [ite_true]
    exact (le_max_right _ _).trans H

theorem openLimit (N : ℕ) (T : Box.Store) (C : ChartZ) (h : Header) (key : Build.Key) :
    blockCap (openBox N T C h key).data.2 ≤ boxCap T := by
  let a := pageC T h.shape
  let t := plane N ⟨a.data.pages,a.reads⟩ key.1 #[]
  have ha : pageCap a.data ≤ boxCap T :=
    sqGet (f:=pageCap) (a:=⟨#[],#[]⟩) rfl T h.shape.1 h.shape.2
  exact (fetchLimit C.s.A (plane N t key.2 #[]) h.address.code).trans
    ((planeLimit (f:=Online.square pairCap) (z:=#[]) rfl N t key.2).trans
      ((planeLimit (f:=Online.square (Online.square pairCap)) (z:=#[]) rfl N
        ⟨a.data.pages,a.reads⟩ key.1).trans ha))

def planFits (M : ℕ) : Level.Plan → Prop
  | .flat _ => True
  | .box C _ _ => ValidBox M C

def indexFits (M : ℕ) (v : Index) :=
  ∀ i j, planFits M ((v.getD i #[]).getD j (.flat .empty))

def layerFits (L : ℕ) (v : BankZ) :=
  ∀ i j, let x := (v.getD i #[]).getD j []
    PileOK (2^(10*L)) x ∧ x.length ≤ 3

theorem accessReady (ht : boxCap T ≤ 2^D) {v : Index} (hi : indexFits M v)
    {t : BankZ} (hf : layerFits L t) (N s d u e : ℕ) :
    partReady L D M (access N T v t s d u e).data := by
  unfold access
  split
  · trivial
  · let i := Transfer.cell N s (Transfer.localSize N d)
    have hv := hi (e/d-1) i
    have hh := hf (e/d) i
    change partReady L D M (some ⟨((t.getD (e/d) #[]).getD i []),
      (gather N T s (denominator N) ((v.getD (e/d-1) #[]).getD i (.flat .empty))).data⟩)
    rw [partReady]
    refine ⟨hh.1,hh.2,?_⟩
    generalize (v.getD (e/d-1) #[]).getD i (.flat .empty) = z at hv ⊢
    cases z with
    | flat => trivial
    | box C a b =>
      have hc : ValidBox M C := hv
      simp only [gather]
      exact ⟨hc.orient _ _ _, (openLimit _ T _ _ _).trans ht⟩

structure ReaderData (L D B M n N s : ℕ) (A : PreparedZ) : Prop where
  boxes : boxCap A.boxes ≤ 2^D
  high : indexFits M A.plans.high ∧ layerFits L A.layers.high
  mid : indexFits M A.plans.mid ∧ layerFits L A.layers.mid
  low : indexFits M A.plans.low ∧ layerFits L A.layers.low
  leaf : ∀ i ≤ N.sqrt, let l := floorBlock (width N 2) i
    leafStored B n (i-l) (Level.leaf N s l A.tails).data

theorem ReaderData.prefix (h : ReaderData L D B M n N s A) (he : e ≤ N.sqrt) :
    piecesReady L D B M n N e (readPrefix N s A e).data := by
  unfold readPrefix
  split
  · trivial
  · exact ⟨accessReady h.boxes h.high.1 h.high.2 _ _ _ _ _,
      accessReady h.boxes h.mid.1 h.mid.2 _ _ _ _ _,
      accessReady h.boxes h.low.1 h.low.2 _ _ _ _ _,h.leaf e he⟩

theorem ReaderData.ready (h : ReaderData L D B M n N s A)
    (hj : ∀ i ≤ N.sqrt, orderedJobs N s i (packedEnd n q N s i (readPrefix N s A i).data))
    (hu : ∀ i ≤ N.sqrt, orderly N s i (packedEnd n q N s i (readPrefix N s A i).data)) :
    ∀ i ≤ N.sqrt, prefixOK L D B M n q N s i (readPrefix N s A i).data :=
  fun i hi => ⟨h.prefix hi,hj i hi,hu i hi⟩

end RegularCount
end Rectangles.Analysis.Digits.Fast
