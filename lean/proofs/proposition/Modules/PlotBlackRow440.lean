import PlotPacked

theorem Plot.rowCert440 (i : ℕ) (lo : 440≤i) (hi : i<450) : Plot.rowCheck i = true := by
  have cases : i=440 ∨ i=441 ∨ i=442 ∨ i=443 ∨ i=444 ∨ i=445 ∨ i=446 ∨
    i=447 ∨ i=448 ∨ i=449 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
