import FastReadLevels
import FastCenterPacket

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

namespace Route
open Calc Level
variable {N s : α → ℕ} {u : α → RowTables} {b : α → Center.Kernel}
variable {r : α → Row} {T : α → Series.Tables} {h : Fin k → Fin Nodal.orders}

def Prepared (N : α → ℕ) (b : α → Center.Kernel) :=
  ∀ x, b x = Center.init (N x) (denominator (N x)) (coeffBits (N x)+7+1)

theorem packetEq (N s : ℕ) (r : Row) (p : Bool) (d : ℕ) (T : Series.Tables)
    (b : Center.Kernel) (hb : b = Center.init N (denominator N) (coeffBits N+7+1)) :
    (Center.fetch b N s (denominator N) r p d T).data =
      (Center.run b.weights N s (denominator N) r p d T).data := by
  rw [hb,Center.fetchEq,Center.init,Center.setupEq]
  rfl

theorem packet (g : Grid W.env N s) (l : LineData W.env r)
    (t : Codec.series.view W T) (v : Codec.scalars.view W (fun x ↦ (b x).weights))
    (hb : Prepared N b) (p : Bool) (d : ℕ) :
    PacketData W.env h (fun x ↦
      (Center.fetch (b x) (N x) (s x) (denominator (N x)) (r x) p d (T x)).data) := by
  have he : (fun x ↦
      (Center.fetch (b x) (N x) (s x) (denominator (N x)) (r x) p d (T x)).data) =
      fun x ↦ (Center.run (b x).weights (N x) (s x) (denominator (N x))
        (r x) p d (T x)).data := funext (fun x ↦ packetEq _ _ _ _ _ _ _ (hb x))
  rw [he]
  obtain ⟨hl,ha,hr⟩ := indices g l
  exact Calc.center g l ⟨v.1,v.2⟩ p d hl (Codec.columns t ha) (Codec.columns t hr)

theorem row (g : Grid W.env N s) (l : LineData W.env r)
    (t : Codec.rowTables.view W u) (hb : Prepared N (fun x ↦ (u x).kernel))
    (p : Bool) (h : Fin k → Fin Nodal.orders) :
    let v := fun x ↦ (getRow (N x) (s x) (denominator (N x)) (r x) p k (u x)).data
    Calc.Powers W.env k (fun x ↦ (v x).powers) ∧
    PacketData W.env h (fun x ↦ (v x).first) ∧ PacketData W.env h (fun x ↦ (v x).second) :=
  ⟨Codec.powers (T:=fun x ↦ (u x).powers) t.2.1 l.last k,
   packet (T:=fun x ↦ (u x).first) g l t.1.1 t.2.2 hb p 1,
   packet (T:=fun x ↦ (u x).second) g l t.1.2 t.2.2 hb p 2⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
