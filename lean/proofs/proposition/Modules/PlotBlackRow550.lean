import PlotPacked

theorem Plot.rowCert550 (i : ℕ) (lo : 550≤i) (hi : i<560) : Plot.rowCheck i = true := by
  have cases : i=550 ∨ i=551 ∨ i=552 ∨ i=553 ∨ i=554 ∨ i=555 ∨ i=556 ∨
    i=557 ∨ i=558 ∨ i=559 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
