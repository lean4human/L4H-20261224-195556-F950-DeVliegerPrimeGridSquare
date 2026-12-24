import PlotPacked

theorem Plot.rowCert670 (i : ℕ) (lo : 670≤i) (hi : i<680) : Plot.rowCheck i = true := by
  have cases : i=670 ∨ i=671 ∨ i=672 ∨ i=673 ∨ i=674 ∨ i=675 ∨ i=676 ∨
    i=677 ∨ i=678 ∨ i=679 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
