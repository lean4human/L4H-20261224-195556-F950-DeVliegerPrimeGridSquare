import PlotFastPrime

theorem PlotSegment.checked040 (i : ℕ) (lo : 40≤i) (hi : i<50) :
    chunk i = composite (width*i) := by
  have cases : i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
