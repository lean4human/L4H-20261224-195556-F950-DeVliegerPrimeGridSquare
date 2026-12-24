import PlotPacked

theorem Plot.rowCert320 (i : ℕ) (lo : 320≤i) (hi : i<330) : Plot.rowCheck i = true := by
  have cases : i=320 ∨ i=321 ∨ i=322 ∨ i=323 ∨ i=324 ∨ i=325 ∨ i=326 ∨
    i=327 ∨ i=328 ∨ i=329 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
