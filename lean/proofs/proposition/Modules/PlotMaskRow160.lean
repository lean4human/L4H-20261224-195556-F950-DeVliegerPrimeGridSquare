import PlotMaskProof

theorem Plot.maskCert160 (i : ℕ) (lo : 160≤i) (hi : i<170) : Plot.maskCheck i = true := by
  have cases : i=160 ∨ i=161 ∨ i=162 ∨ i=163 ∨ i=164 ∨ i=165 ∨ i=166 ∨
    i=167 ∨ i=168 ∨ i=169 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
