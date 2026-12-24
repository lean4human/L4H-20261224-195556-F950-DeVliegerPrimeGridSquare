import PlotPacked

theorem Plot.rowCert470 (i : ℕ) (lo : 470≤i) (hi : i<480) : Plot.rowCheck i = true := by
  have cases : i=470 ∨ i=471 ∨ i=472 ∨ i=473 ∨ i=474 ∨ i=475 ∨ i=476 ∨
    i=477 ∨ i=478 ∨ i=479 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
