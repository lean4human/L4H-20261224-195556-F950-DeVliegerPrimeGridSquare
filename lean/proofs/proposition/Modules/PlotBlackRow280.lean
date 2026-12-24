import PlotPacked

theorem Plot.rowCert280 (i : ℕ) (lo : 280≤i) (hi : i<290) : Plot.rowCheck i = true := by
  have cases : i=280 ∨ i=281 ∨ i=282 ∨ i=283 ∨ i=284 ∨ i=285 ∨ i=286 ∨
    i=287 ∨ i=288 ∨ i=289 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
