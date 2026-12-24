import PlotMaskProof

theorem Plot.maskCert230 (i : ℕ) (lo : 230≤i) (hi : i<240) : Plot.maskCheck i = true := by
  have cases : i=230 ∨ i=231 ∨ i=232 ∨ i=233 ∨ i=234 ∨ i=235 ∨ i=236 ∨
    i=237 ∨ i=238 ∨ i=239 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
