import PlotPacked

theorem Plot.rowCert530 (i : ℕ) (lo : 530≤i) (hi : i<540) : Plot.rowCheck i = true := by
  have cases : i=530 ∨ i=531 ∨ i=532 ∨ i=533 ∨ i=534 ∨ i=535 ∨ i=536 ∨
    i=537 ∨ i=538 ∨ i=539 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
