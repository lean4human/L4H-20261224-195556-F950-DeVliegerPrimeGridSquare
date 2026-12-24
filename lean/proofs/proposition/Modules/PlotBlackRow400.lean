import PlotPacked

theorem Plot.rowCert400 (i : ℕ) (lo : 400≤i) (hi : i<410) : Plot.rowCheck i = true := by
  have cases : i=400 ∨ i=401 ∨ i=402 ∨ i=403 ∨ i=404 ∨ i=405 ∨ i=406 ∨
    i=407 ∨ i=408 ∨ i=409 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
