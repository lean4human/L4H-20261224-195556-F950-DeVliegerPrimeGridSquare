import PlotPacked

theorem Plot.rowCert290 (i : ℕ) (lo : 290≤i) (hi : i<300) : Plot.rowCheck i = true := by
  have cases : i=290 ∨ i=291 ∨ i=292 ∨ i=293 ∨ i=294 ∨ i=295 ∨ i=296 ∨
    i=297 ∨ i=298 ∨ i=299 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
