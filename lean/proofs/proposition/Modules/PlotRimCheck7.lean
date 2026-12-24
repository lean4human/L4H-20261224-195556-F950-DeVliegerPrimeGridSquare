import PlotRimCore

theorem PlotRimCore.checked7 (i : ℕ) (lo : 7 ≤ i) (hi : i < 14) :
    rimChunk i = sourceChunk i := by
  have cases : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact beq_iff_eq.mp (by decide +kernel)
