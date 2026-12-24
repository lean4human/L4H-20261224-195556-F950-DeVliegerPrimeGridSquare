import PlotPacked

theorem Plot.rowCert610 (i : ℕ) (lo : 610≤i) (hi : i<620) : Plot.rowCheck i = true := by
  have cases : i=610 ∨ i=611 ∨ i=612 ∨ i=613 ∨ i=614 ∨ i=615 ∨ i=616 ∨
    i=617 ∨ i=618 ∨ i=619 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
