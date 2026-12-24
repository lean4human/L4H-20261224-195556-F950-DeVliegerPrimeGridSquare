import PlotPacked

theorem Plot.rowCert340 (i : ℕ) (lo : 340≤i) (hi : i<350) : Plot.rowCheck i = true := by
  have cases : i=340 ∨ i=341 ∨ i=342 ∨ i=343 ∨ i=344 ∨ i=345 ∨ i=346 ∨
    i=347 ∨ i=348 ∨ i=349 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
