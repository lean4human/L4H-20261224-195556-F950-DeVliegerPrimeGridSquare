import PlotPacked

theorem Plot.rowCert560 (i : ℕ) (lo : 560≤i) (hi : i<570) : Plot.rowCheck i = true := by
  have cases : i=560 ∨ i=561 ∨ i=562 ∨ i=563 ∨ i=564 ∨ i=565 ∨ i=566 ∨
    i=567 ∨ i=568 ∨ i=569 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
