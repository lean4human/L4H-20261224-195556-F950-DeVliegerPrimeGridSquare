import PlotPacked

theorem Plot.rowCert720 (i : ℕ) (lo : 720≤i) (hi : i<730) : Plot.rowCheck i = true := by
  have cases : i=720 ∨ i=721 ∨ i=722 ∨ i=723 ∨ i=724 ∨ i=725 ∨ i=726 ∨
    i=727 ∨ i=728 ∨ i=729 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
