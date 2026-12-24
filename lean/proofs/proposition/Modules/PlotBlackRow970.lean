import PlotPacked

private theorem check970 : Plot.rowCheck 970 = true := by decide +kernel

private theorem check971 : Plot.rowCheck 971 = true := by decide +kernel

private theorem check972 : Plot.rowCheck 972 = true := by decide +kernel

private theorem check973 : Plot.rowCheck 973 = true := by decide +kernel

private theorem check974 : Plot.rowCheck 974 = true := by decide +kernel

private theorem check975 : Plot.rowCheck 975 = true := by decide +kernel

private theorem check976 : Plot.rowCheck 976 = true := by decide +kernel

private theorem check977 : Plot.rowCheck 977 = true := by decide +kernel

private theorem check978 : Plot.rowCheck 978 = true := by decide +kernel

private theorem check979 : Plot.rowCheck 979 = true := by decide +kernel

theorem Plot.rowCert970 (i : ℕ) (lo : 970≤i) (hi : i<980) : Plot.rowCheck i = true := by
  have cases : i=970 ∨ i=971 ∨ i=972 ∨ i=973 ∨ i=974 ∨ i=975 ∨ i=976 ∨
    i=977 ∨ i=978 ∨ i=979 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check970
  · exact check971
  · exact check972
  · exact check973
  · exact check974
  · exact check975
  · exact check976
  · exact check977
  · exact check978
  · exact check979
