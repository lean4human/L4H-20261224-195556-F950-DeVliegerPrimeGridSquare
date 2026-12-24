import PlotPacked

theorem Plot.rowCert350 (i : ℕ) (lo : 350≤i) (hi : i<360) : Plot.rowCheck i = true := by
  have cases : i=350 ∨ i=351 ∨ i=352 ∨ i=353 ∨ i=354 ∨ i=355 ∨ i=356 ∨
    i=357 ∨ i=358 ∨ i=359 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
