import PlotPacked

private theorem check800 : Plot.rowCheck 800 = true := by decide +kernel

private theorem check801 : Plot.rowCheck 801 = true := by decide +kernel

private theorem check802 : Plot.rowCheck 802 = true := by decide +kernel

private theorem check803 : Plot.rowCheck 803 = true := by decide +kernel

private theorem check804 : Plot.rowCheck 804 = true := by decide +kernel

private theorem check805 : Plot.rowCheck 805 = true := by decide +kernel

private theorem check806 : Plot.rowCheck 806 = true := by decide +kernel

private theorem check807 : Plot.rowCheck 807 = true := by decide +kernel

private theorem check808 : Plot.rowCheck 808 = true := by decide +kernel

private theorem check809 : Plot.rowCheck 809 = true := by decide +kernel

theorem Plot.rowCert800 (i : ℕ) (lo : 800≤i) (hi : i<810) : Plot.rowCheck i = true := by
  have cases : i=800 ∨ i=801 ∨ i=802 ∨ i=803 ∨ i=804 ∨ i=805 ∨ i=806 ∨
    i=807 ∨ i=808 ∨ i=809 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check800
  · exact check801
  · exact check802
  · exact check803
  · exact check804
  · exact check805
  · exact check806
  · exact check807
  · exact check808
  · exact check809
