import PlotPacked

theorem Plot.rowCert260 (i : ℕ) (lo : 260≤i) (hi : i<270) : Plot.rowCheck i = true := by
  have cases : i=260 ∨ i=261 ∨ i=262 ∨ i=263 ∨ i=264 ∨ i=265 ∨ i=266 ∨
    i=267 ∨ i=268 ∨ i=269 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
