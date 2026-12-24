import PlotMaskProof

theorem Plot.maskCert250 (i : ℕ) (lo : 250≤i) (hi : i<260) : Plot.maskCheck i = true := by
  have cases : i=250 ∨ i=251 ∨ i=252 ∨ i=253 ∨ i=254 ∨ i=255 ∨ i=256 ∨
    i=257 ∨ i=258 ∨ i=259 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
