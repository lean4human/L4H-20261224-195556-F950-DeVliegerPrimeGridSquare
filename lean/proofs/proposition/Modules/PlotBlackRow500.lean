import PlotPacked

theorem Plot.rowCert500 (i : ℕ) (lo : 500≤i) (hi : i<510) : Plot.rowCheck i = true := by
  have cases : i=500 ∨ i=501 ∨ i=502 ∨ i=503 ∨ i=504 ∨ i=505 ∨ i=506 ∨
    i=507 ∨ i=508 ∨ i=509 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
