import PlotMaskProof

theorem Plot.maskCert180 (i : ℕ) (lo : 180≤i) (hi : i<190) : Plot.maskCheck i = true := by
  have cases : i=180 ∨ i=181 ∨ i=182 ∨ i=183 ∨ i=184 ∨ i=185 ∨ i=186 ∨
    i=187 ∨ i=188 ∨ i=189 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
