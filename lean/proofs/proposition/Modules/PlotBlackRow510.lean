import PlotPacked

theorem Plot.rowCert510 (i : ℕ) (lo : 510≤i) (hi : i<520) : Plot.rowCheck i = true := by
  have cases : i=510 ∨ i=511 ∨ i=512 ∨ i=513 ∨ i=514 ∨ i=515 ∨ i=516 ∨
    i=517 ∨ i=518 ∨ i=519 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
