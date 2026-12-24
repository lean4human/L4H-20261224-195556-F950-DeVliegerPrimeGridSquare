import PlotPacked

theorem Plot.rowCert390 (i : ℕ) (lo : 390≤i) (hi : i<400) : Plot.rowCheck i = true := by
  have cases : i=390 ∨ i=391 ∨ i=392 ∨ i=393 ∨ i=394 ∨ i=395 ∨ i=396 ∨
    i=397 ∨ i=398 ∨ i=399 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
