import PlotPacked

theorem Plot.rowCert460 (i : ℕ) (lo : 460≤i) (hi : i<470) : Plot.rowCheck i = true := by
  have cases : i=460 ∨ i=461 ∨ i=462 ∨ i=463 ∨ i=464 ∨ i=465 ∨ i=466 ∨
    i=467 ∨ i=468 ∨ i=469 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
