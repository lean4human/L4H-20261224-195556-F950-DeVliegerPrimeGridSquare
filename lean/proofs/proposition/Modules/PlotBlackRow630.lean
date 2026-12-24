import PlotPacked

theorem Plot.rowCert630 (i : ℕ) (lo : 630≤i) (hi : i<640) : Plot.rowCheck i = true := by
  have cases : i=630 ∨ i=631 ∨ i=632 ∨ i=633 ∨ i=634 ∨ i=635 ∨ i=636 ∨
    i=637 ∨ i=638 ∨ i=639 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
