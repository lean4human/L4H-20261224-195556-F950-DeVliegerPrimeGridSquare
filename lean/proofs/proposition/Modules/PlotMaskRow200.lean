import PlotMaskProof

theorem Plot.maskCert200 (i : ℕ) (lo : 200≤i) (hi : i<210) : Plot.maskCheck i = true := by
  have cases : i=200 ∨ i=201 ∨ i=202 ∨ i=203 ∨ i=204 ∨ i=205 ∨ i=206 ∨
    i=207 ∨ i=208 ∨ i=209 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
