import PlotPacked

theorem Plot.rowCert370 (i : ℕ) (lo : 370≤i) (hi : i<380) : Plot.rowCheck i = true := by
  have cases : i=370 ∨ i=371 ∨ i=372 ∨ i=373 ∨ i=374 ∨ i=375 ∨ i=376 ∨
    i=377 ∨ i=378 ∨ i=379 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
