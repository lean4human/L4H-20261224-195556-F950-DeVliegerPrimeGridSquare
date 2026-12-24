import PlotMaskProof

theorem Plot.maskCert140 (i : ℕ) (lo : 140≤i) (hi : i<150) : Plot.maskCheck i = true := by
  have cases : i=140 ∨ i=141 ∨ i=142 ∨ i=143 ∨ i=144 ∨ i=145 ∨ i=146 ∨
    i=147 ∨ i=148 ∨ i=149 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
