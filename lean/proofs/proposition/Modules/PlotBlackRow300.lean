import PlotPacked

theorem Plot.rowCert300 (i : ℕ) (lo : 300≤i) (hi : i<310) : Plot.rowCheck i = true := by
  have cases : i=300 ∨ i=301 ∨ i=302 ∨ i=303 ∨ i=304 ∨ i=305 ∨ i=306 ∨
    i=307 ∨ i=308 ∨ i=309 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
