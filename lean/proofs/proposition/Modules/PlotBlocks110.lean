import PlotFastPrime

theorem PlotSegment.checked110 (i : ℕ) (lo : 110≤i) (hi : i<120) :
    chunk i = composite (width*i) := by
  have cases : i=110 ∨ i=111 ∨ i=112 ∨ i=113 ∨ i=114 ∨ i=115 ∨ i=116 ∨ i=117 ∨ i=118 ∨ i=119 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
