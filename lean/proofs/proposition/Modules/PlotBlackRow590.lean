import PlotPacked

theorem Plot.rowCert590 (i : ℕ) (lo : 590≤i) (hi : i<600) : Plot.rowCheck i = true := by
  have cases : i=590 ∨ i=591 ∨ i=592 ∨ i=593 ∨ i=594 ∨ i=595 ∨ i=596 ∨
    i=597 ∨ i=598 ∨ i=599 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
