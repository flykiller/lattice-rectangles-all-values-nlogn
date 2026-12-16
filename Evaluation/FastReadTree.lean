import FastReadLeaf

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Codec
open Calc Level

def shape := unsigned.pair unsigned

def address : Codec Nodal.Address :=
  ((vec.pair flag).pair shape).via (fun v ↦ (v.code,v.first,v.stop))

def header : Codec Level.Header := (shape.pair address).via (fun v ↦ (v.shape,v.address))

def noHeader : Level.Header := ⟨(0,0),⟨(0,false),0,0⟩⟩

def unfoldPlan : Level.Plan → Bool × Tips × ChartZ × Level.Header × Level.Header
  | .flat t => (false,t,noChart,noHeader,noHeader)
  | .box c h g => (true,.empty,c,h,g)

def plan : Codec Level.Plan :=
  (flag.pair (tips.pair (chart.pair (header.pair header)))).via unfoldPlan

theorem planCases {v : α → Level.Plan} (h : plan.view W v) :
    ∃ (b : α → Bool) (t : α → Tips) (c : α → ChartZ) (u z : α → Level.Header),
      (∀ x, v x = if b x then .box (c x) (u x) (z x) else .flat (t x)) ∧
        Flag W.env b ∧ tips.view W t ∧ Chart W.env c ∧ header.view W u ∧ header.view W z := by
  refine ⟨fun x ↦ (unfoldPlan (v x)).1,fun x ↦ (unfoldPlan (v x)).2.1,
    fun x ↦ (unfoldPlan (v x)).2.2.1,fun x ↦ (unfoldPlan (v x)).2.2.2.1,
    fun x ↦ (unfoldPlan (v x)).2.2.2.2,?_,h⟩
  have hh : ∀ a : Level.Plan, a = if (unfoldPlan a).1 then
      .box (unfoldPlan a).2.2.1 (unfoldPlan a).2.2.2.1 (unfoldPlan a).2.2.2.2
    else .flat (unfoldPlan a).2.1 := by intro a; cases a <;> rfl
  exact fun _ ↦ hh _

def indexes : Codec Level.Index := plan.plane (.flat .empty)

def indices : Codec Indices :=
  (indexes.pair (indexes.pair indexes)).via (fun v ↦ (v.high,v.mid,v.low))

def pile : Codec Transfer.Pile :=
  ((unsigned.pair vecList).array (0,#[])).via List.toArray

def bank : Codec BankZ := pile.plane []

def layers : Codec Layers :=
  (bank.pair (bank.pair bank)).via (fun v ↦ (v.high,v.mid,v.low))

def block : Codec Box.Block :=
  ((unsigned.array 0).pair (vecList.pair (vec.plane 0))).via
    (fun v ↦ (v.ranks,v.reserved,v.sums))

def rows : Codec Box.Rows := (block.pair block).plane (Box.empty,Box.empty)

def page : Codec Box.PageZ :=
  ((rows.plane #[]).plane #[]).via (fun v ↦ v.pages)

def boxes : Codec Box.Store := page.plane ⟨#[],#[]⟩

def tree : Codec PreparedZ :=
  ((boxes.pair indices).pair (layers.pair cache)).via
    (fun v ↦ ((v.boxes,v.plans),v.layers,v.tails))

structure LevelView (W : World α) (bag : α → PreparedZ) : Prop where
  boxes : Codec.boxes.view W (fun x ↦ (bag x).boxes)
  plans : indices.view W (fun x ↦ (bag x).plans)
  coeff : layers.view W (fun x ↦ (bag x).layers)
  leaf : cache.view W (fun x ↦ (bag x).tails)

theorem unpack {v : α → PreparedZ} (h : tree.view W v) : LevelView W v :=
  ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
