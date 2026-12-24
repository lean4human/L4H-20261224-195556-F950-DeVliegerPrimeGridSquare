import PlotPacked

private theorem check890 : Plot.rowCheck 890 = true := by decide +kernel

private theorem check891 : Plot.rowCheck 891 = true := by decide +kernel

private theorem check892 : Plot.rowCheck 892 = true := by decide +kernel

private theorem check893 : Plot.rowCheck 893 = true := by decide +kernel

private theorem check894 : Plot.rowCheck 894 = true := by decide +kernel

private theorem check895 : Plot.rowCheck 895 = true := by decide +kernel

private theorem check896 : Plot.rowCheck 896 = true := by decide +kernel

private theorem check897 : Plot.rowCheck 897 = true := by decide +kernel

private theorem check898 : Plot.rowCheck 898 = true := by decide +kernel

private theorem check899 : Plot.rowCheck 899 = true := by decide +kernel

theorem Plot.rowCert890 (i : ℕ) (lo : 890≤i) (hi : i<900) : Plot.rowCheck i = true := by
  have cases : i=890 ∨ i=891 ∨ i=892 ∨ i=893 ∨ i=894 ∨ i=895 ∨ i=896 ∨
    i=897 ∨ i=898 ∨ i=899 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check890
  · exact check891
  · exact check892
  · exact check893
  · exact check894
  · exact check895
  · exact check896
  · exact check897
  · exact check898
  · exact check899
