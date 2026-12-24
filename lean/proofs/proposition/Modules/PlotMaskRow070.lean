import PlotMaskProof

theorem Plot.maskCert070 (i : ℕ) (lo : 70≤i) (hi : i<80) : Plot.maskCheck i = true := by
  have cases : i=70 ∨ i=71 ∨ i=72 ∨ i=73 ∨ i=74 ∨ i=75 ∨ i=76 ∨
    i=77 ∨ i=78 ∨ i=79 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
