import PlotFastPrime

theorem PlotSegment.checked020 (i : ℕ) (lo : 20≤i) (hi : i<30) :
    chunk i = composite (width*i) := by
  have cases : i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
