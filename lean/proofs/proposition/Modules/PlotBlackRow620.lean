import PlotPacked

theorem Plot.rowCert620 (i : ℕ) (lo : 620≤i) (hi : i<630) : Plot.rowCheck i = true := by
  have cases : i=620 ∨ i=621 ∨ i=622 ∨ i=623 ∨ i=624 ∨ i=625 ∨ i=626 ∨
    i=627 ∨ i=628 ∨ i=629 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
