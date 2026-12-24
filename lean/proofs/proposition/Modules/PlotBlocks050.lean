import PlotFastPrime

theorem PlotSegment.checked050 (i : ℕ) (lo : 50≤i) (hi : i<60) :
    chunk i = composite (width*i) := by
  have cases : i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
