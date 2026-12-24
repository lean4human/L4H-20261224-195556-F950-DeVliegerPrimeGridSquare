import PlotPacked

theorem Plot.rowCert360 (i : ℕ) (lo : 360≤i) (hi : i<370) : Plot.rowCheck i = true := by
  have cases : i=360 ∨ i=361 ∨ i=362 ∨ i=363 ∨ i=364 ∨ i=365 ∨ i=366 ∨
    i=367 ∨ i=368 ∨ i=369 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
