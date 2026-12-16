import FastPileBound
import FastReaderBounds
import FastLevelDepth

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level Transfer
open TransferWidth (BankOK)
variable {L : ℕ}

theorem layerBuilt {k h : ℕ} {T : BankZ} (hb : BankOK (2^k) T)
    (ht : Level.Bounded h T) (hk : k ≤ 10*L) (hh : h ≤ 3) : layerFits L T := by
  intro i j
  exact ⟨TransferWidth.PileOK.up (hb i j) (Nat.pow_le_pow_right (by decide) hk),
    (ht i j).1.trans hh⟩

def layersFit (L : ℕ) (V : Layers) : Prop :=
  layerFits L V.high ∧ layerFits L V.mid ∧ layerFits L V.low

theorem layersBuilt {V : Layers} (hl : BankOK (2^(8*L)) V.low)
    (hm : BankOK (2^(9*L)) V.mid) (hh : BankOK (2^(10*L)) V.high)
    (h1 : Level.Bounded 1 V.low) (h2 : Level.Bounded 2 V.mid) (h3 : Level.Bounded 3 V.high) :
    layersFit L V :=
  ⟨layerBuilt hh h3 le_rfl le_rfl, layerBuilt hm h2 (by omega) (by decide),
    layerBuilt hl h1 (by omega) (by decide)⟩

theorem builtSizes (A : ℕ → Weights) (b k N : ℕ) (w p : Bool) (R : ReadZ) :
    let V := Level.build A b k N w p R
    BankOK (2^(8*L)) V.low → BankOK (2^(9*L)) V.mid → BankOK (2^(10*L)) V.high →
    layersFit L V := by
  intro V hl hm hh
  obtain ⟨h1,h2,h3⟩ := Level.depth A b k N w p R
  exact layersBuilt hl hm hh h1 h2 h3

end Rectangles.Analysis.Digits.Fast.RegularCount
