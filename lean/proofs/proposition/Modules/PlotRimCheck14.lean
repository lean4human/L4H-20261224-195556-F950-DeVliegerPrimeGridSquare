import PlotRimCore

theorem PlotRimCore.checked14 (i : ℕ) (lo : 14 ≤ i) (hi : i < 21) :
    rimChunk i = sourceChunk i := by
  have cases : i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact beq_iff_eq.mp (by decide +kernel)
