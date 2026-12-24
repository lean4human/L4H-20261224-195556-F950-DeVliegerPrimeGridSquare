import PlotMaskProof

theorem Plot.maskCert090 (i : ℕ) (lo : 90≤i) (hi : i<100) : Plot.maskCheck i = true := by
  have cases : i=90 ∨ i=91 ∨ i=92 ∨ i=93 ∨ i=94 ∨ i=95 ∨ i=96 ∨
    i=97 ∨ i=98 ∨ i=99 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
