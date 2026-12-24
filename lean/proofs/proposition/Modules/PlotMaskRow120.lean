import PlotMaskProof

theorem Plot.maskCert120 (i : ℕ) (lo : 120≤i) (hi : i<130) : Plot.maskCheck i = true := by
  have cases : i=120 ∨ i=121 ∨ i=122 ∨ i=123 ∨ i=124 ∨ i=125 ∨ i=126 ∨
    i=127 ∨ i=128 ∨ i=129 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
