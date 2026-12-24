import PlotPacked

theorem Plot.rowCert430 (i : ℕ) (lo : 430≤i) (hi : i<440) : Plot.rowCheck i = true := by
  have cases : i=430 ∨ i=431 ∨ i=432 ∨ i=433 ∨ i=434 ∨ i=435 ∨ i=436 ∨
    i=437 ∨ i=438 ∨ i=439 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
