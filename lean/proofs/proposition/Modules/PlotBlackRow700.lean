import PlotPacked

theorem Plot.rowCert700 (i : ℕ) (lo : 700≤i) (hi : i<710) : Plot.rowCheck i = true := by
  have cases : i=700 ∨ i=701 ∨ i=702 ∨ i=703 ∨ i=704 ∨ i=705 ∨ i=706 ∨
    i=707 ∨ i=708 ∨ i=709 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
