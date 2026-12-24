import PlotPacked

private theorem check980 : Plot.rowCheck 980 = true := by decide +kernel

private theorem check981 : Plot.rowCheck 981 = true := by decide +kernel

private theorem check982 : Plot.rowCheck 982 = true := by decide +kernel

private theorem check983 : Plot.rowCheck 983 = true := by decide +kernel

private theorem check984 : Plot.rowCheck 984 = true := by decide +kernel

private theorem check985 : Plot.rowCheck 985 = true := by decide +kernel

private theorem check986 : Plot.rowCheck 986 = true := by decide +kernel

private theorem check987 : Plot.rowCheck 987 = true := by decide +kernel

private theorem check988 : Plot.rowCheck 988 = true := by decide +kernel

private theorem check989 : Plot.rowCheck 989 = true := by decide +kernel

theorem Plot.rowCert980 (i : ℕ) (lo : 980≤i) (hi : i<990) : Plot.rowCheck i = true := by
  have cases : i=980 ∨ i=981 ∨ i=982 ∨ i=983 ∨ i=984 ∨ i=985 ∨ i=986 ∨
    i=987 ∨ i=988 ∨ i=989 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check980
  · exact check981
  · exact check982
  · exact check983
  · exact check984
  · exact check985
  · exact check986
  · exact check987
  · exact check988
  · exact check989
