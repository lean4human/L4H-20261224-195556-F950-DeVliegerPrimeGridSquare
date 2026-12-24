import PlotPacked

theorem Plot.rowCert310 (i : ℕ) (lo : 310≤i) (hi : i<320) : Plot.rowCheck i = true := by
  have cases : i=310 ∨ i=311 ∨ i=312 ∨ i=313 ∨ i=314 ∨ i=315 ∨ i=316 ∨
    i=317 ∨ i=318 ∨ i=319 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
