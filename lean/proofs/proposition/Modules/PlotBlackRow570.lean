import PlotPacked

theorem Plot.rowCert570 (i : ℕ) (lo : 570≤i) (hi : i<580) : Plot.rowCheck i = true := by
  have cases : i=570 ∨ i=571 ∨ i=572 ∨ i=573 ∨ i=574 ∨ i=575 ∨ i=576 ∨
    i=577 ∨ i=578 ∨ i=579 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
