import PlotPacked

theorem Plot.rowCert710 (i : ℕ) (lo : 710≤i) (hi : i<720) : Plot.rowCheck i = true := by
  have cases : i=710 ∨ i=711 ∨ i=712 ∨ i=713 ∨ i=714 ∨ i=715 ∨ i=716 ∨
    i=717 ∨ i=718 ∨ i=719 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
