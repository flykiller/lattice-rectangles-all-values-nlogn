import Certified
import Corners

/- paper/main.tex, res:main, lines 77-98 and 817-822.
A uniform program with eight registers. Input in r0, output in the first N memory
cells. Arithmetic is unsigned modulo 2^w. No oracle, MUL, DIV or preloaded table.
The program cannot observe the space bound. A fault never counts as a halt. -/
namespace Rectangles.Paper
open Analysis
abbrev Reg := Fin 8
abbrev Word (w : ℕ) := Fin (2^w)

inductive Op where
  | add | sub | shl | shr | band | bor | xor | lt

inductive Instr where
  | one (d : Reg)
  | alu (op : Op) (d x y : Reg)
  | read (d a : Reg)
  | write (a x : Reg)
  | branch (x : Reg) (target : ℕ)
  | halt

abbrev Program := List Instr
structure State (w : ℕ) where
  pc : ℕ
  reg : Reg → Word w
  mem : ℕ → Word w

variable {w : ℕ}
def wrap (w x : ℕ) : Word w := ⟨x % 2^w, Nat.mod_lt _ (by positivity)⟩
def init (w N : ℕ) : State w :=
  ⟨0,fun r => wrap w (if r = 0 then N else 0),fun _ => wrap w 0⟩

def alu (op : Op) (x y : Word w) : Word w :=
  wrap w (match op with
    | .add => x.val + y.val
    | .sub => 2^w + x.val - y.val
    | .shl => if y.val < w then x.val <<< y.val else 0
    | .shr => x.val >>> y.val
    | .band => x.val &&& y.val
    | .bor => x.val ||| y.val
    | .xor => x.val ^^^ y.val
    | .lt => if x.val < y.val then 1 else 0)

def bits (x : Word w) := Nat.clog 2 (x.val+1)
def put (s : State w) (r : Reg) (x : Word w) : State w :=
  { s with pc := s.pc+1, reg := Function.update s.reg r x }

-- Charge for two control words, opcode, operands and result. For memory
-- operations the first data operand is the actual address.
def charge (a b c : Word w) := 2*w+1+bits a+bits b+bits c

def step (p : Program) (space : ℕ) (s : State w) : Option (State w × ℕ) :=
  match p[s.pc]? with
  | some (.one d) => some (put s d (wrap w 1), charge (wrap w 0) (wrap w 0) (wrap w 1))
  | some (.alu op d x y) =>
    let z := alu op (s.reg x) (s.reg y)
    some (put s d z, charge (s.reg x) (s.reg y) z)
  | some (.read d a) =>
    let i := s.reg a
    if i.val < space then some (put s d (s.mem i.val), charge i (s.mem i.val) (s.mem i.val))
    else none
  | some (.write a x) =>
    let i := s.reg a
    if i.val < space then
      some ({s with pc := s.pc+1, mem := Function.update s.mem i.val (s.reg x)},
        charge i (s.reg x) (s.reg x))
    else none
  | some (.branch x k) =>
    some ({s with pc := if (s.reg x).val = 0 then k else s.pc+1},
      charge (s.reg x) (wrap w 0) (wrap w 0))
  | _ => none

inductive Runs (p : Program) (m : ℕ) : State w → State w → ℕ → ℕ → Prop where
  | halt {s} (h : p[s.pc]? = some .halt) : Runs p m s s 1 (2*w+1)
  | more {s t u k b c} (h : step p m s = some (t,c)) (rest : Runs p m t u k b) :
      Runs p m s u (k+1) (b+c)

def Exact (N : ℕ) (s : State w) : Prop :=
  ∀ i < N, (s.mem i).val = (Geometry.rectangles (i+1)).card

-- The witnesses p, a, C are fixed before N. The additional 9 words
-- include all registers and the instruction counter. The program is fixed.
def Fits (p : Program) (N w m : ℕ) : Prop :=
  N ≤ m ∧ N < 2^w ∧ m ≤ 2^w ∧ p.length ≤ 2^w ∧
  ∀ x k, Instr.branch x k ∈ p → k < p.length

def WordGoal : Prop :=
  ∃ (p : Program) (a C : ℕ), 0 < a ∧ ∀ N : ℕ,
    let w := a * precision N
    ∃ (m k b : ℕ) (s : State w), Fits p N w m ∧
      Runs p m (init w N) s k b ∧ Exact N s ∧
      k ≤ C*(N+1)*precision N ∧ m+9 ≤ C*(N+1)

-- OPEN. This definition records the statement and introduces no assumption.
def Main : Prop :=
  ∃ (p : Program) (a C : ℕ), 0 < a ∧ ∀ N : ℕ,
    let w := a * precision N
    ∃ (m k b : ℕ) (s : State w), Fits p N w m ∧
      Runs p m (init w N) s k b ∧ Exact N s ∧
      k ≤ C*(N+1)*precision N ∧ m+9 ≤ C*(N+1) ∧
      b ≤ C*(N+1)*precision N^2 ∧ (m+9)*w ≤ C*(N+1)*precision N

end Rectangles.Paper
