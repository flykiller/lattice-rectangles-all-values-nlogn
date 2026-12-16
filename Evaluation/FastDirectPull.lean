import FastDirectQuery
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 160000
attribute [local irreducible] Catalogue.columns Catalogue.bitsQ LeafBank.material Catalogue.bank Direction.table Direction.computed matrixBits Box.model
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

open Nodal (orders)
variable {m t k : ℕ}

structure Sources where
  boxes : Box.Store
  leaves : Cache × Cache
  count : ℕ
  degree : ℕ

def sources (N : ℕ) : Sources :=
  let v := Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)
  let n := v+1
  let q := 6*n
  ⟨Catalogue.bank n q (Catalogue.width n q N) N Direction.computed,
    (LeafBank.material N false,LeafBank.material N true),n,q⟩

inductive Payload where
  | whole (l n : ℕ) (u : Leaf)
  | focused (k : ℕ) (v : NearPacket)

def loadAt (z : Sources) (N t : ℕ) (w : Bool) (x : ℤ) (d : ℕ) : Line.Job → Payload
  | .whole l r => .whole l (r-l) (Short.fetchZ N (if w then z.leaves.2 else z.leaves.1) x d l)
  | .focused k l r =>
    let plan := Level.prepare N z.boxes t k l r
    .focused k (packNear z.degree z.count (gather N z.boxes x d plan).data).data

theorem packets (N t k l r : ℕ) (x : ℤ) (d : ℕ) (w : Bool) :
    loadAt (sources N) N t w x d (.focused k l r) =
    .focused k (packNear Build.Q Build.D
      (Level.fetch N (Box.model N) x d (Level.prepare N (Box.model N) t k l r))).data := by
  have hs : sources N = ⟨Direction.store N Direction.table,
      (LeafBank.material N false,LeafBank.material N true),Build.D,Build.Q⟩ := by
    simp only [sources,Catalogue.orderEq,Catalogue.widthEq,Direction.computedEq]
    rfl
  rw [loadAt,hs]
  have hb : Direction.store N Box.angles = Box.model N := Catalogue.bankEq N
  have he := Direction.gatherEq N Build.Q Build.D t k l r x d
  rw [hb,(Level.gatherEq N (Box.model N) x d _).1] at he
  exact congrArg (fun v : Series.Counted NearPacket => Payload.focused k v.data) he

noncomputable def interpret (N t : ℕ) (x : ℝ) (w p : Bool) : Payload → ℂ
  | .focused k v => packetValue N t k x w p v
  | .whole l n u =>
    (match u.tips.getD n Tips.empty with
    | .empty => 0
    | .one a => Nodal.targetRow N x w p (l+a)
    | .many a b c => Nodal.arrayRow N x w p (extract (Nodal.angle N x) (l+a) (l+b) (l+c))) +
    Fixed.farValue N x l n p u

theorem wholeEq (N t l r : ℕ) (x : ℤ) {d : ℕ} (hd : 0 < d) (w p : Bool) :
    interpret N t ((x:ℝ)/d) w p (loadAt (sources N) N t w x d (.whole l r)) =
      Fixed.lookup N ((x:ℝ)/d) l (r-l) w p (LeafBank.material N w) := by
  have hu : Short.fetchZ N (LeafBank.material N w) x d l =
      Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N ((x:ℝ)/d) l) := by
    rw [← Short.keyEq N x hd]
    rfl
  have hv : (if w then (sources N).leaves.2 else (sources N).leaves.1) = LeafBank.material N w := by
    cases w <;> rfl
  rw [loadAt,hv,hu]
  rfl
