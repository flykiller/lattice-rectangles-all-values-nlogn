import FastReaderRoom
import FastPacketFinish
import FastTableBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits

theorem preparedModes (T : ℕ → RowTables)
    (ht : ∀ N, (T N).powers = makePowers N orders) (dirs : ℕ → ℕ → Array VecZ)
    (V : Bool → Bool → ℕ → Layers) (X : Bool → ℕ → Cache) :
    ModeData orders T (fun w p N ↦ Level.make N
      (Catalogue.bank orders Build.Q (Words.boxBits N) N dirs) (V w p N) (X w N)) := by
  refine ⟨Nat.succ_pos _,ht,fun _ _ _ ↦ rfl,?_⟩
  intro w p N _
  have hb := computedBank N dirs
  rw [Catalogue.widthEq] at hb
  exact hb

theorem builtModes (T : ℕ → RowTables)
    (ht : ∀ N, (T N).powers = makePowers N orders) (dirs : ℕ → ℕ → Array VecZ)
    (V : Bool → Bool → ℕ → Layers) (X : Bool → ℕ → Cache) (d : ℕ) :
    ∃ C : ℕ, ∀ w p N s, 2^32 ≤ N → s < grid N → 32 ≤ d*precision N →
      let A := Level.make N (Catalogue.bank orders Build.Q (Words.boxBits N) N dirs)
        (V w p N) (X w N)
      ReaderRoom orders N (d*precision N) (C*precision N) ∧
      readyPacket (C*precision N) matrixBits orders Build.Q N s (regularDigits orders N w (T N))
        (fieldDigits orders Build.Q N w A) w :=
  (preparedModes T ht dirs V X).ready matrixBits Build.Q d

end Rectangles.Analysis.Digits.Fast.RegularCount
