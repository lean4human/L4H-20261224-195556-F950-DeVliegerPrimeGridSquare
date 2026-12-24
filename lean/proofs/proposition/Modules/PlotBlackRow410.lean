import PlotPacked

theorem Plot.rowCert410 (i : ℕ) (lo : 410≤i) (hi : i<420) : Plot.rowCheck i = true := by
  have cases : i=410 ∨ i=411 ∨ i=412 ∨ i=413 ∨ i=414 ∨ i=415 ∨ i=416 ∨
    i=417 ∨ i=418 ∨ i=419 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
