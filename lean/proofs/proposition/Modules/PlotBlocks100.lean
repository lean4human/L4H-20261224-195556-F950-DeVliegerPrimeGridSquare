import PlotFastPrime

theorem PlotSegment.checked100 (i : ℕ) (lo : 100≤i) (hi : i<110) :
    chunk i = composite (width*i) := by
  have cases : i=100 ∨ i=101 ∨ i=102 ∨ i=103 ∨ i=104 ∨ i=105 ∨ i=106 ∨ i=107 ∨ i=108 ∨ i=109 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
