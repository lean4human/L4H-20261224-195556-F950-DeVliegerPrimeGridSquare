import PlotPacked

theorem Plot.rowCert660 (i : ℕ) (lo : 660≤i) (hi : i<670) : Plot.rowCheck i = true := by
  have cases : i=660 ∨ i=661 ∨ i=662 ∨ i=663 ∨ i=664 ∨ i=665 ∨ i=666 ∨
    i=667 ∨ i=668 ∨ i=669 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
