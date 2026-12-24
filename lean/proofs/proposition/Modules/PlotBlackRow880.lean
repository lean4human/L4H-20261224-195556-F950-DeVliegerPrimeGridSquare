import PlotPacked

private theorem check880 : Plot.rowCheck 880 = true := by decide +kernel

private theorem check881 : Plot.rowCheck 881 = true := by decide +kernel

private theorem check882 : Plot.rowCheck 882 = true := by decide +kernel

private theorem check883 : Plot.rowCheck 883 = true := by decide +kernel

private theorem check884 : Plot.rowCheck 884 = true := by decide +kernel

private theorem check885 : Plot.rowCheck 885 = true := by decide +kernel

private theorem check886 : Plot.rowCheck 886 = true := by decide +kernel

private theorem check887 : Plot.rowCheck 887 = true := by decide +kernel

private theorem check888 : Plot.rowCheck 888 = true := by decide +kernel

private theorem check889 : Plot.rowCheck 889 = true := by decide +kernel

theorem Plot.rowCert880 (i : ℕ) (lo : 880≤i) (hi : i<890) : Plot.rowCheck i = true := by
  have cases : i=880 ∨ i=881 ∨ i=882 ∨ i=883 ∨ i=884 ∨ i=885 ∨ i=886 ∨
    i=887 ∨ i=888 ∨ i=889 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check880
  · exact check881
  · exact check882
  · exact check883
  · exact check884
  · exact check885
  · exact check886
  · exact check887
  · exact check888
  · exact check889
