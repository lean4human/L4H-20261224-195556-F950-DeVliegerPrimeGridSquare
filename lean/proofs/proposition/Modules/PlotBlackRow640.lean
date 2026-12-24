import PlotPacked

theorem Plot.rowCert640 (i : ℕ) (lo : 640≤i) (hi : i<650) : Plot.rowCheck i = true := by
  have cases : i=640 ∨ i=641 ∨ i=642 ∨ i=643 ∨ i=644 ∨ i=645 ∨ i=646 ∨
    i=647 ∨ i=648 ∨ i=649 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
