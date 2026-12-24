import PlotPacked

private theorem check860 : Plot.rowCheck 860 = true := by decide +kernel

private theorem check861 : Plot.rowCheck 861 = true := by decide +kernel

private theorem check862 : Plot.rowCheck 862 = true := by decide +kernel

private theorem check863 : Plot.rowCheck 863 = true := by decide +kernel

private theorem check864 : Plot.rowCheck 864 = true := by decide +kernel

private theorem check865 : Plot.rowCheck 865 = true := by decide +kernel

private theorem check866 : Plot.rowCheck 866 = true := by decide +kernel

private theorem check867 : Plot.rowCheck 867 = true := by decide +kernel

private theorem check868 : Plot.rowCheck 868 = true := by decide +kernel

private theorem check869 : Plot.rowCheck 869 = true := by decide +kernel

theorem Plot.rowCert860 (i : ℕ) (lo : 860≤i) (hi : i<870) : Plot.rowCheck i = true := by
  have cases : i=860 ∨ i=861 ∨ i=862 ∨ i=863 ∨ i=864 ∨ i=865 ∨ i=866 ∨
    i=867 ∨ i=868 ∨ i=869 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check860
  · exact check861
  · exact check862
  · exact check863
  · exact check864
  · exact check865
  · exact check866
  · exact check867
  · exact check868
  · exact check869
