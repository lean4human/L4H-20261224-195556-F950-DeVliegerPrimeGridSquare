import PlotPacked

theorem Plot.rowCert270 (i : ℕ) (lo : 270≤i) (hi : i<280) : Plot.rowCheck i = true := by
  have cases : i=270 ∨ i=271 ∨ i=272 ∨ i=273 ∨ i=274 ∨ i=275 ∨ i=276 ∨
    i=277 ∨ i=278 ∨ i=279 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
