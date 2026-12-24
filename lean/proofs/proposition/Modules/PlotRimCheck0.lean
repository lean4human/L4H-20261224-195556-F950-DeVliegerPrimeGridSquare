import PlotRimCore

theorem PlotRimCore.checked0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 7) :
    rimChunk i = sourceChunk i := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact beq_iff_eq.mp (by decide +kernel)
