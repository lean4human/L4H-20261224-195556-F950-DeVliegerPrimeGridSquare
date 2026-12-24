import PlotPacked

private theorem check850 : Plot.rowCheck 850 = true := by decide +kernel

private theorem check851 : Plot.rowCheck 851 = true := by decide +kernel

private theorem check852 : Plot.rowCheck 852 = true := by decide +kernel

private theorem check853 : Plot.rowCheck 853 = true := by decide +kernel

private theorem check854 : Plot.rowCheck 854 = true := by decide +kernel

private theorem check855 : Plot.rowCheck 855 = true := by decide +kernel

private theorem check856 : Plot.rowCheck 856 = true := by decide +kernel

private theorem check857 : Plot.rowCheck 857 = true := by decide +kernel

private theorem check858 : Plot.rowCheck 858 = true := by decide +kernel

private theorem check859 : Plot.rowCheck 859 = true := by decide +kernel

theorem Plot.rowCert850 (i : ℕ) (lo : 850≤i) (hi : i<860) : Plot.rowCheck i = true := by
  have cases : i=850 ∨ i=851 ∨ i=852 ∨ i=853 ∨ i=854 ∨ i=855 ∨ i=856 ∨
    i=857 ∨ i=858 ∨ i=859 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check850
  · exact check851
  · exact check852
  · exact check853
  · exact check854
  · exact check855
  · exact check856
  · exact check857
  · exact check858
  · exact check859
