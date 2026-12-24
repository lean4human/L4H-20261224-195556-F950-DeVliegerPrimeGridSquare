import PlotPacked

theorem Plot.rowCert580 (i : ℕ) (lo : 580≤i) (hi : i<590) : Plot.rowCheck i = true := by
  have cases : i=580 ∨ i=581 ∨ i=582 ∨ i=583 ∨ i=584 ∨ i=585 ∨ i=586 ∨
    i=587 ∨ i=588 ∨ i=589 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
