import FastCyclicItem
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N n i j k d b m a : ℕ}


-- Each step materializes its complete array. Later reads never replay a prefix.
def advance (n N a i j d : ℕ) (hn : n = orders) (p : Bool) (k : ℕ) (v : Words.Vector) : Words.Vector :=
  let t := Array.ofFn fun r : Fin n =>
    let w := v ⟨r.val,hn ▸ r.isLt⟩
    w + encodeAt n N (k+1) p (sample n N a i j d (k+1) r.val)
  fun s => t.getD s.val 0

def column (n N a i j d : ℕ) (hn : n = orders) (p : Bool) :=
  (Build.fill (0:Words.Vector) (advance n N a i j d hn p) N.sqrt).out

def cube (n N d : ℕ) (hn : n = orders) (p : Bool) : Series.Store :=
  Array.ofFn fun a : Fin (Nat.clog 2 (N+2)+1) =>
    Array.ofFn fun i : Fin (514*Short.radius N+1) =>
      Array.ofFn fun j : Fin (514*Short.radius N+1) =>
        column n N a i j d hn p

def tables (n N d : ℕ) (hn : n = orders) : Series.Tables := ⟨cube n N d hn false,cube n N d hn true⟩

theorem advanceEq (N a i j : ℕ) (hd : d = 1 ∨ d = 2) (p : Bool) :
    advance orders N a i j d rfl p = Words.advance N a i j d p := by
  funext k v t
  unfold advance
  rw [tabGet _ _ t.isLt]
  simp only [Fin.eta,sampleEq _ _ _ _ _ t hd,Words.advance]

theorem columnEq (N a i j : ℕ) (hd : d = 1 ∨ d = 2) (p : Bool) :
    column orders N a i j d rfl p = Words.rowRun N a i j d p := by
  rw [column,advanceEq N a i j hd p,(Build.fillSpec _ _ _).1]
  rfl

theorem cubeEq (N : ℕ) (hd : d = 1 ∨ d = 2) (p : Bool) :
    cube orders N d rfl p = Nodal.cube N d p := by
  simp only [cube,columnEq _ _ _ _ hd]
  rfl

theorem tablesEq (N : ℕ) (hd : d = 1 ∨ d = 2) :
    tables orders N d rfl = Series.model N d := by
  rw [tables,cubeEq N hd,cubeEq N hd]
  rfl

