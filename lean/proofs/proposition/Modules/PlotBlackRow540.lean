import PlotPacked

theorem Plot.rowCert540 (i : ℕ) (lo : 540≤i) (hi : i<550) : Plot.rowCheck i = true := by
  have cases : i=540 ∨ i=541 ∨ i=542 ∨ i=543 ∨ i=544 ∨ i=545 ∨ i=546 ∨
    i=547 ∨ i=548 ∨ i=549 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
