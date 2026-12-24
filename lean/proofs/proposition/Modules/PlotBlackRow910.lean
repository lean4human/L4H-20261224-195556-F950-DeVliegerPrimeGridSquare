import PlotPacked

private theorem check910 : Plot.rowCheck 910 = true := by decide +kernel

private theorem check911 : Plot.rowCheck 911 = true := by decide +kernel

private theorem check912 : Plot.rowCheck 912 = true := by decide +kernel

private theorem check913 : Plot.rowCheck 913 = true := by decide +kernel

private theorem check914 : Plot.rowCheck 914 = true := by decide +kernel

private theorem check915 : Plot.rowCheck 915 = true := by decide +kernel

private theorem check916 : Plot.rowCheck 916 = true := by decide +kernel

private theorem check917 : Plot.rowCheck 917 = true := by decide +kernel

private theorem check918 : Plot.rowCheck 918 = true := by decide +kernel

private theorem check919 : Plot.rowCheck 919 = true := by decide +kernel

theorem Plot.rowCert910 (i : ℕ) (lo : 910≤i) (hi : i<920) : Plot.rowCheck i = true := by
  have cases : i=910 ∨ i=911 ∨ i=912 ∨ i=913 ∨ i=914 ∨ i=915 ∨ i=916 ∨
    i=917 ∨ i=918 ∨ i=919 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check910
  · exact check911
  · exact check912
  · exact check913
  · exact check914
  · exact check915
  · exact check916
  · exact check917
  · exact check918
  · exact check919
