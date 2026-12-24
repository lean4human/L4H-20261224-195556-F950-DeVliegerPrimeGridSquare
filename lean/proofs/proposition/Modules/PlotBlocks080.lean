import PlotFastPrime

theorem PlotSegment.checked080 (i : ℕ) (lo : 80≤i) (hi : i<90) :
    chunk i = composite (width*i) := by
  have cases : i=80 ∨ i=81 ∨ i=82 ∨ i=83 ∨ i=84 ∨ i=85 ∨ i=86 ∨ i=87 ∨ i=88 ∨ i=89 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
