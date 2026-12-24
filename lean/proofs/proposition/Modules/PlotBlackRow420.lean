import PlotPacked

theorem Plot.rowCert420 (i : ℕ) (lo : 420≤i) (hi : i<430) : Plot.rowCheck i = true := by
  have cases : i=420 ∨ i=421 ∨ i=422 ∨ i=423 ∨ i=424 ∨ i=425 ∨ i=426 ∨
    i=427 ∨ i=428 ∨ i=429 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
