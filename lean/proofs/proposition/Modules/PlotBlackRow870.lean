import PlotPacked

private theorem check870 : Plot.rowCheck 870 = true := by decide +kernel

private theorem check871 : Plot.rowCheck 871 = true := by decide +kernel

private theorem check872 : Plot.rowCheck 872 = true := by decide +kernel

private theorem check873 : Plot.rowCheck 873 = true := by decide +kernel

private theorem check874 : Plot.rowCheck 874 = true := by decide +kernel

private theorem check875 : Plot.rowCheck 875 = true := by decide +kernel

private theorem check876 : Plot.rowCheck 876 = true := by decide +kernel

private theorem check877 : Plot.rowCheck 877 = true := by decide +kernel

private theorem check878 : Plot.rowCheck 878 = true := by decide +kernel

private theorem check879 : Plot.rowCheck 879 = true := by decide +kernel

theorem Plot.rowCert870 (i : ℕ) (lo : 870≤i) (hi : i<880) : Plot.rowCheck i = true := by
  have cases : i=870 ∨ i=871 ∨ i=872 ∨ i=873 ∨ i=874 ∨ i=875 ∨ i=876 ∨
    i=877 ∨ i=878 ∨ i=879 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check870
  · exact check871
  · exact check872
  · exact check873
  · exact check874
  · exact check875
  · exact check876
  · exact check877
  · exact check878
  · exact check879
