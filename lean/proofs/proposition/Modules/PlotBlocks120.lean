import PlotFastPrime

theorem PlotSegment.checked120 (i : ℕ) (lo : 120≤i) (hi : i<123) :
    chunk i = composite (width*i) := by
  have cases : i=120 ∨ i=121 ∨ i=122 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel
