import PlotMaskProof

theorem Plot.maskCert190 (i : ℕ) (lo : 190≤i) (hi : i<200) : Plot.maskCheck i = true := by
  have cases : i=190 ∨ i=191 ∨ i=192 ∨ i=193 ∨ i=194 ∨ i=195 ∨ i=196 ∨
    i=197 ∨ i=198 ∨ i=199 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
