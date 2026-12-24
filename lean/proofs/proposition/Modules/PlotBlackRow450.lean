import PlotPacked

theorem Plot.rowCert450 (i : ℕ) (lo : 450≤i) (hi : i<460) : Plot.rowCheck i = true := by
  have cases : i=450 ∨ i=451 ∨ i=452 ∨ i=453 ∨ i=454 ∨ i=455 ∨ i=456 ∨
    i=457 ∨ i=458 ∨ i=459 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
