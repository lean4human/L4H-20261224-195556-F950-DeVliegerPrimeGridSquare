import PlotPacked

private theorem check950 : Plot.rowCheck 950 = true := by decide +kernel

private theorem check951 : Plot.rowCheck 951 = true := by decide +kernel

private theorem check952 : Plot.rowCheck 952 = true := by decide +kernel

private theorem check953 : Plot.rowCheck 953 = true := by decide +kernel

private theorem check954 : Plot.rowCheck 954 = true := by decide +kernel

private theorem check955 : Plot.rowCheck 955 = true := by decide +kernel

private theorem check956 : Plot.rowCheck 956 = true := by decide +kernel

private theorem check957 : Plot.rowCheck 957 = true := by decide +kernel

private theorem check958 : Plot.rowCheck 958 = true := by decide +kernel

private theorem check959 : Plot.rowCheck 959 = true := by decide +kernel

theorem Plot.rowCert950 (i : ℕ) (lo : 950≤i) (hi : i<960) : Plot.rowCheck i = true := by
  have cases : i=950 ∨ i=951 ∨ i=952 ∨ i=953 ∨ i=954 ∨ i=955 ∨ i=956 ∨
    i=957 ∨ i=958 ∨ i=959 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check950
  · exact check951
  · exact check952
  · exact check953
  · exact check954
  · exact check955
  · exact check956
  · exact check957
  · exact check958
  · exact check959
