import PlotPacked

theorem Plot.rowCert170 (i : ℕ) (lo : 170≤i) (hi : i<180) : Plot.rowCheck i = true := by
  have cases : i=170 ∨ i=171 ∨ i=172 ∨ i=173 ∨ i=174 ∨ i=175 ∨ i=176 ∨
    i=177 ∨ i=178 ∨ i=179 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
