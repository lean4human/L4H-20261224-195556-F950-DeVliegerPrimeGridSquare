import PlotPacked

private theorem check990 : Plot.rowCheck 990 = true := by decide +kernel

private theorem check991 : Plot.rowCheck 991 = true := by decide +kernel

private theorem check992 : Plot.rowCheck 992 = true := by decide +kernel

private theorem check993 : Plot.rowCheck 993 = true := by decide +kernel

private theorem check994 : Plot.rowCheck 994 = true := by decide +kernel

private theorem check995 : Plot.rowCheck 995 = true := by decide +kernel

private theorem check996 : Plot.rowCheck 996 = true := by decide +kernel

private theorem check997 : Plot.rowCheck 997 = true := by decide +kernel

private theorem check998 : Plot.rowCheck 998 = true := by decide +kernel

private theorem check999 : Plot.rowCheck 999 = true := by decide +kernel

theorem Plot.rowCert990 (i : ℕ) (lo : 990≤i) (hi : i<1000) : Plot.rowCheck i = true := by
  have cases : i=990 ∨ i=991 ∨ i=992 ∨ i=993 ∨ i=994 ∨ i=995 ∨ i=996 ∨
    i=997 ∨ i=998 ∨ i=999 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check990
  · exact check991
  · exact check992
  · exact check993
  · exact check994
  · exact check995
  · exact check996
  · exact check997
  · exact check998
  · exact check999
