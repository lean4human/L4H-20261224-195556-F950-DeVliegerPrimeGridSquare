import PlotPacked

theorem Plot.rowCert650 (i : ℕ) (lo : 650≤i) (hi : i<660) : Plot.rowCheck i = true := by
  have cases : i=650 ∨ i=651 ∨ i=652 ∨ i=653 ∨ i=654 ∨ i=655 ∨ i=656 ∨
    i=657 ∨ i=658 ∨ i=659 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
