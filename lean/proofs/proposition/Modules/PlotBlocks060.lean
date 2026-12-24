import PlotFastPrime

theorem PlotSegment.checked060 (i : ℕ) (lo : 60≤i) (hi : i<70) :
    chunk i = composite (width*i) := by
  have cases : i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨ i=66 ∨ i=67 ∨ i=68 ∨ i=69 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
