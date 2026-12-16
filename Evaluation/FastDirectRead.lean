import FastDirectNodes
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

abbrev Evaluator := ℕ → ℕ → Bool → Bool → ℤ → ℕ → Payload → VecZ

def bits (N : ℕ) := coeffBits N + precision N + Catalogue.bitsQ Catalogue.columns + 2 + 2
theorem bitsEq (N : ℕ) : bits N = nodeBits N+2 := by rw [bits,Catalogue.bitsEq,nodeBits]

-- Keep Wide.numerator as a specification. Look up the same 94 integers by array index.
def indexed (N t m : ℕ) (i : Transfer.I) : ℕ × ℕ :=
  (1048576 * Transfer.cell N t m + Catalogue.abscissae.getD i.val 0,1048576*(16*N.sqrt*m))

theorem indexedEq (N t m : ℕ) (i : Transfer.I) : indexed N t m i = Transfer.node N t m i := by
  rw [indexed,Catalogue.abscissaEq]
  rfl

def gatherNodes (z : Sources) (N : ℕ) (f : Evaluator) : ReadZ :=
  fun t m w p q i =>
    let a := indexed N t m i
    f N t w p a.1 a.2 (loadAt z N t w a.1 a.2 q)

def accurateAt (N : ℕ) (f : Evaluator) :=
  ∀ t m w p q, 0 < m → Nodal.valid N m q → ∀ i : Fin 94,
    let a := Transfer.node N t m i
    let u := loadAt (sources N) N t w a.1 a.2 q
    ‖unpack (bits N) (f N t w p a.1 a.2 u) - interpret N t ((a.1:ℝ)/a.2) w p u‖ ≤ stepSize (bits N)

theorem readerValid {f : Evaluator} (hn : 2^32 ≤ N) (hf : accurateAt N f) :
    onValid N (reader (bits N) (gatherNodes (sources N) N f)) := by
  intro t m w p q hm hv i
  simp only [Transfer.reader,Transfer.values,gatherNodes,indexedEq]
  have h := hf t m w p q hm hv i
  have hh := loaded hn hm hv t i w p
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h hh).trans_eq ?_)
  rw [bitsEq,Fixed.splitBudget]

def buildFour (N : ℕ) (f : Evaluator) :=
  setup N (bits N) (gatherNodes (sources N) N f)

theorem answers {f : Evaluator} (hn : 2^32 ≤ N) (hf : accurateAt N f) :
    let z := buildFour N f
    ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
      let a := Direct.query z s l r w p
      0 < a.den ∧ (l > r → Series.val a = 0) ∧
      ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
        (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1 :=
  direct hn (readerValid hn hf)

