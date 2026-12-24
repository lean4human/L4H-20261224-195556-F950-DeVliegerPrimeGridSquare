import PlotMaskProof

theorem Plot.maskCert210 (i : ℕ) (lo : 210≤i) (hi : i<220) : Plot.maskCheck i = true := by
  have cases : i=210 ∨ i=211 ∨ i=212 ∨ i=213 ∨ i=214 ∨ i=215 ∨ i=216 ∨
    i=217 ∨ i=218 ∨ i=219 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
