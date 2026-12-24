import PlotPacked

private theorem check930 : Plot.rowCheck 930 = true := by decide +kernel

private theorem check931 : Plot.rowCheck 931 = true := by decide +kernel

private theorem check932 : Plot.rowCheck 932 = true := by decide +kernel

private theorem check933 : Plot.rowCheck 933 = true := by decide +kernel

private theorem check934 : Plot.rowCheck 934 = true := by decide +kernel

private theorem check935 : Plot.rowCheck 935 = true := by decide +kernel

private theorem check936 : Plot.rowCheck 936 = true := by decide +kernel

private theorem check937 : Plot.rowCheck 937 = true := by decide +kernel

private theorem check938 : Plot.rowCheck 938 = true := by decide +kernel

private theorem check939 : Plot.rowCheck 939 = true := by decide +kernel

theorem Plot.rowCert930 (i : ℕ) (lo : 930≤i) (hi : i<940) : Plot.rowCheck i = true := by
  have cases : i=930 ∨ i=931 ∨ i=932 ∨ i=933 ∨ i=934 ∨ i=935 ∨ i=936 ∨
    i=937 ∨ i=938 ∨ i=939 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check930
  · exact check931
  · exact check932
  · exact check933
  · exact check934
  · exact check935
  · exact check936
  · exact check937
  · exact check938
  · exact check939
