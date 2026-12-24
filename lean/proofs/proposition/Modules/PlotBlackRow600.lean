import PlotPacked

theorem Plot.rowCert600 (i : ℕ) (lo : 600≤i) (hi : i<610) : Plot.rowCheck i = true := by
  have cases : i=600 ∨ i=601 ∨ i=602 ∨ i=603 ∨ i=604 ∨ i=605 ∨ i=606 ∨
    i=607 ∨ i=608 ∨ i=609 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
