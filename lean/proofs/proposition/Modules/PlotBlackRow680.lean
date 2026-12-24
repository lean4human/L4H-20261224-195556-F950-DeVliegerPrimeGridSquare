import PlotPacked

theorem Plot.rowCert680 (i : ℕ) (lo : 680≤i) (hi : i<690) : Plot.rowCheck i = true := by
  have cases : i=680 ∨ i=681 ∨ i=682 ∨ i=683 ∨ i=684 ∨ i=685 ∨ i=686 ∨
    i=687 ∨ i=688 ∨ i=689 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
