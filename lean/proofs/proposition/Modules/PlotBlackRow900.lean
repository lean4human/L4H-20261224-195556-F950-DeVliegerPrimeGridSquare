import PlotPacked

private theorem check900 : Plot.rowCheck 900 = true := by decide +kernel

private theorem check901 : Plot.rowCheck 901 = true := by decide +kernel

private theorem check902 : Plot.rowCheck 902 = true := by decide +kernel

private theorem check903 : Plot.rowCheck 903 = true := by decide +kernel

private theorem check904 : Plot.rowCheck 904 = true := by decide +kernel

private theorem check905 : Plot.rowCheck 905 = true := by decide +kernel

private theorem check906 : Plot.rowCheck 906 = true := by decide +kernel

private theorem check907 : Plot.rowCheck 907 = true := by decide +kernel

private theorem check908 : Plot.rowCheck 908 = true := by decide +kernel

private theorem check909 : Plot.rowCheck 909 = true := by decide +kernel

theorem Plot.rowCert900 (i : ℕ) (lo : 900≤i) (hi : i<910) : Plot.rowCheck i = true := by
  have cases : i=900 ∨ i=901 ∨ i=902 ∨ i=903 ∨ i=904 ∨ i=905 ∨ i=906 ∨
    i=907 ∨ i=908 ∨ i=909 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check900
  · exact check901
  · exact check902
  · exact check903
  · exact check904
  · exact check905
  · exact check906
  · exact check907
  · exact check908
  · exact check909
