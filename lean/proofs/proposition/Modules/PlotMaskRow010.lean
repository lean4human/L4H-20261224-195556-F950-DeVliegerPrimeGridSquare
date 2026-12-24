import PlotMaskProof

theorem Plot.maskCert010 (i : ℕ) (lo : 10≤i) (hi : i<20) : Plot.maskCheck i = true := by
  have cases : i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨
    i=17 ∨ i=18 ∨ i=19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
