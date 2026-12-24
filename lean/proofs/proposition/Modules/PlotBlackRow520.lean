import PlotPacked

theorem Plot.rowCert520 (i : ℕ) (lo : 520≤i) (hi : i<530) : Plot.rowCheck i = true := by
  have cases : i=520 ∨ i=521 ∨ i=522 ∨ i=523 ∨ i=524 ∨ i=525 ∨ i=526 ∨
    i=527 ∨ i=528 ∨ i=529 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
