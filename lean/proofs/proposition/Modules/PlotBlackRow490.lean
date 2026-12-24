import PlotPacked

theorem Plot.rowCert490 (i : ℕ) (lo : 490≤i) (hi : i<500) : Plot.rowCheck i = true := by
  have cases : i=490 ∨ i=491 ∨ i=492 ∨ i=493 ∨ i=494 ∨ i=495 ∨ i=496 ∨
    i=497 ∨ i=498 ∨ i=499 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
