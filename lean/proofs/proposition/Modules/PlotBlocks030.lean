import PlotFastPrime

theorem PlotSegment.checked030 (i : ℕ) (lo : 30≤i) (hi : i<40) :
    chunk i = composite (width*i) := by
  have cases : i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
