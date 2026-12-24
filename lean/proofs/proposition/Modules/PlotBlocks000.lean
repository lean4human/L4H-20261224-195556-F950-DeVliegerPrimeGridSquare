import PlotFastPrime

theorem PlotSegment.checked000 (i : ℕ) (lo : 0≤i) (hi : i<10) :
    chunk i = composite (width*i) := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
