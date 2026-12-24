import PlotPacked

theorem Plot.rowCert380 (i : ℕ) (lo : 380≤i) (hi : i<390) : Plot.rowCheck i = true := by
  have cases : i=380 ∨ i=381 ∨ i=382 ∨ i=383 ∨ i=384 ∨ i=385 ∨ i=386 ∨
    i=387 ∨ i=388 ∨ i=389 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
