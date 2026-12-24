import PlotMaskProof

theorem Plot.maskCert220 (i : ℕ) (lo : 220≤i) (hi : i<230) : Plot.maskCheck i = true := by
  have cases : i=220 ∨ i=221 ∨ i=222 ∨ i=223 ∨ i=224 ∨ i=225 ∨ i=226 ∨
    i=227 ∨ i=228 ∨ i=229 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
