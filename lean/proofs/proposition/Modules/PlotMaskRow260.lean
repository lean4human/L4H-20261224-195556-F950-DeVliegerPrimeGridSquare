import PlotMaskProof

theorem Plot.maskCert260 (i : ℕ) (lo : 260≤i) (hi : i<266) : Plot.maskCheck i = true := by
  have cases : i=260 ∨ i=261 ∨ i=262 ∨ i=263 ∨ i=264 ∨ i=265 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
