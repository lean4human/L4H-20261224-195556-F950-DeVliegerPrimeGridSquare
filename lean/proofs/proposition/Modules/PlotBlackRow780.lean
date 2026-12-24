import PlotPacked

private theorem check780 : Plot.rowCheck 780 = true := by decide +kernel

private theorem check781 : Plot.rowCheck 781 = true := by decide +kernel

private theorem check782 : Plot.rowCheck 782 = true := by decide +kernel

private theorem check783 : Plot.rowCheck 783 = true := by decide +kernel

private theorem check784 : Plot.rowCheck 784 = true := by decide +kernel

private theorem check785 : Plot.rowCheck 785 = true := by decide +kernel

private theorem check786 : Plot.rowCheck 786 = true := by decide +kernel

private theorem check787 : Plot.rowCheck 787 = true := by decide +kernel

private theorem check788 : Plot.rowCheck 788 = true := by decide +kernel

private theorem check789 : Plot.rowCheck 789 = true := by decide +kernel

theorem Plot.rowCert780 (i : ℕ) (lo : 780≤i) (hi : i<790) : Plot.rowCheck i = true := by
  have cases : i=780 ∨ i=781 ∨ i=782 ∨ i=783 ∨ i=784 ∨ i=785 ∨ i=786 ∨
    i=787 ∨ i=788 ∨ i=789 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check780
  · exact check781
  · exact check782
  · exact check783
  · exact check784
  · exact check785
  · exact check786
  · exact check787
  · exact check788
  · exact check789
