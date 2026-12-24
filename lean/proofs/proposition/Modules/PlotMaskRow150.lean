import PlotMaskProof

theorem Plot.maskCert150 (i : ℕ) (lo : 150≤i) (hi : i<160) : Plot.maskCheck i = true := by
  have cases : i=150 ∨ i=151 ∨ i=152 ∨ i=153 ∨ i=154 ∨ i=155 ∨ i=156 ∨
    i=157 ∨ i=158 ∨ i=159 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
