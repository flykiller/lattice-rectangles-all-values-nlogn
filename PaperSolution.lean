import FastWholeWord
import PaperBits

namespace Rectangles.Paper
open Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow.Cells.Setup.Whole

/-- A single finite word program works for every input, including zero. -/
theorem provedWord : WordGoal := Unified.wordGoal

/-- Both bit bounds apply to the very same execution as the word bounds. -/
theorem provedMain : Main := mainOfWord provedWord

end Rectangles.Paper
