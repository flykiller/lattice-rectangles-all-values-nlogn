import FastAdaptiveFields
import FastPacketBound

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
set_option maxHeartbeats 600000
variable {n N s q : ℕ}

-- All four queries use the same word size. No constants depend on the input.
theorem modeBound (f : Bool → Bool → ℕ → ℕ)
    (h : ∀ w p, ∃ d : ℕ, ∀ N, 2^32 ≤ N → f w p N ≤ d*precision N) :
    ∃ d : ℕ, ∀ w p N, 2^32 ≤ N → f w p N ≤ d*precision N := by
  obtain ⟨a,ha⟩ := h false false
  obtain ⟨b,hb⟩ := h false true
  obtain ⟨c,hc⟩ := h true false
  obtain ⟨d,hd⟩ := h true true
  refine ⟨max (max a b) (max c d), fun w p N hN ↦ ?_⟩
  cases w <;> cases p
  · exact (ha N hN).trans (Nat.mul_le_mul_right _ (le_max_of_le_left (le_max_left _ _)))
  · exact (hb N hN).trans (Nat.mul_le_mul_right _ (le_max_of_le_left (le_max_right _ _)))
  · exact (hc N hN).trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left _ _)))
  · exact (hd N hN).trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _)))

def regularDigits (n N : ℕ) (w : Bool) (T : RowTables) : ℕ :=
  coeffBits N + 7 + extra (Online.regularCap n N (Interp.mass n (nodeSamples n N w)) T)

def fieldDigits (n q N : ℕ) (w : Bool) (A : PreparedZ) : ℕ :=
  let f := Online.endpointCap n q N (Interp.mass n (nodeSamples n N w)) A w
  coeffBits N + 7 + extra (f+f)

structure ModeData (n : ℕ) (T : ℕ → RowTables) (A : Bool → Bool → ℕ → PreparedZ) : Prop where
  count : 0 < n
  powers : ∀ N, (T N).powers = makePowers N n
  plans : ∀ w p N, (A w p N).plans = Level.precompute N (A w p N).boxes
  boxes : ∀ w p N, 2^32 ≤ N → Online.boxCap (A w p N).boxes ≤ 2^Words.boxSigned N

variable {T : ℕ → RowTables} {A : Bool → Bool → ℕ → PreparedZ}

theorem ModeData.precisions (h : ModeData n T A) (q : ℕ) :
    ∃ d D : ℕ, ∀ w p N, 2^32 ≤ N →
      regularDigits n N w (T N) ≤ d*precision N ∧
      fieldDigits n q N w (A w p N) ≤ D*precision N := by
  obtain ⟨d,hd⟩ := modeBound (fun w _ N ↦ regularDigits n N w (T N))
    (fun w _ ↦ regularPrecision h.count w h.powers)
  obtain ⟨D,hD⟩ := modeBound (fun w p N ↦ fieldDigits n q N w (A w p N))
    (fun w p ↦ fieldPrecision h.count w q (A w p) (h.plans w p) (h.boxes w p))
  exact ⟨d,D, fun w p N hN ↦ ⟨hd w p N hN,hD w p N hN⟩⟩

def readyPacket (L m n q N s a A : ℕ) (w : Bool) : Prop :=
  PacketSource L n q N s (coeffBits N+2) (Catalogue.leafWidth m n N)
    (Catalogue.width n q N) a A (Catalogue.sampleWidth n N)
    ((Regular.common N).eval a) ((Regular.common N).eval A)
    (nodeSamples n N w) (Interp.roots n a) (Interp.roots n A) (inverseScale N A)

-- The lower bound R leaves room for both endpoint readers.
theorem ModeData.packets (h : ModeData n T A) (m q R : ℕ) :
    ∃ C : ℕ, R ≤ C ∧ ∀ w p N s, 2^32 ≤ N → s < grid N →
      readyPacket (C*precision N) m n q N s (regularDigits n N w (T N))
        (fieldDigits n q N w (A w p N)) w := by
  obtain ⟨d,D,hd⟩ := h.precisions q
  refine ⟨sourceFactor m n q (d+R) D, by unfold sourceFactor; omega, ?_⟩
  intro w p N s hN hs
  obtain ⟨hr,hf⟩ := hd w p N hN
  exact packetBuilt hN hs h.count (hr.trans (Nat.mul_le_mul_right _ (Nat.le_add_right d R)))
    hf m q w

end Rectangles.Analysis.Digits.Fast.RegularCount
