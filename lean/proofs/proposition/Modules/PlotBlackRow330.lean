import PlotPacked

theorem Plot.rowCert330 (i : ℕ) (lo : 330≤i) (hi : i<340) : Plot.rowCheck i = true := by
  have cases : i=330 ∨ i=331 ∨ i=332 ∨ i=333 ∨ i=334 ∨ i=335 ∨ i=336 ∨
    i=337 ∨ i=338 ∨ i=339 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
