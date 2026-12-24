import PlotPacked

theorem Plot.rowCert240 (i : ℕ) (lo : 240≤i) (hi : i<250) : Plot.rowCheck i = true := by
  have cases : i=240 ∨ i=241 ∨ i=242 ∨ i=243 ∨ i=244 ∨ i=245 ∨ i=246 ∨
    i=247 ∨ i=248 ∨ i=249 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
