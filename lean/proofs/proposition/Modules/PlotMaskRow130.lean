import PlotMaskProof

theorem Plot.maskCert130 (i : ℕ) (lo : 130≤i) (hi : i<140) : Plot.maskCheck i = true := by
  have cases : i=130 ∨ i=131 ∨ i=132 ∨ i=133 ∨ i=134 ∨ i=135 ∨ i=136 ∨
    i=137 ∨ i=138 ∨ i=139 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
