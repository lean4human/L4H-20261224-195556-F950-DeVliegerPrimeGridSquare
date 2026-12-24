import PlotPacked

theorem Plot.rowCert480 (i : ℕ) (lo : 480≤i) (hi : i<490) : Plot.rowCheck i = true := by
  have cases : i=480 ∨ i=481 ∨ i=482 ∨ i=483 ∨ i=484 ∨ i=485 ∨ i=486 ∨
    i=487 ∨ i=488 ∨ i=489 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
