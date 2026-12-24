import PlotPacked

private theorem check960 : Plot.rowCheck 960 = true := by decide +kernel

private theorem check961 : Plot.rowCheck 961 = true := by decide +kernel

private theorem check962 : Plot.rowCheck 962 = true := by decide +kernel

private theorem check963 : Plot.rowCheck 963 = true := by decide +kernel

private theorem check964 : Plot.rowCheck 964 = true := by decide +kernel

private theorem check965 : Plot.rowCheck 965 = true := by decide +kernel

private theorem check966 : Plot.rowCheck 966 = true := by decide +kernel

private theorem check967 : Plot.rowCheck 967 = true := by decide +kernel

private theorem check968 : Plot.rowCheck 968 = true := by decide +kernel

private theorem check969 : Plot.rowCheck 969 = true := by decide +kernel

theorem Plot.rowCert960 (i : ℕ) (lo : 960≤i) (hi : i<970) : Plot.rowCheck i = true := by
  have cases : i=960 ∨ i=961 ∨ i=962 ∨ i=963 ∨ i=964 ∨ i=965 ∨ i=966 ∨
    i=967 ∨ i=968 ∨ i=969 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check960
  · exact check961
  · exact check962
  · exact check963
  · exact check964
  · exact check965
  · exact check966
  · exact check967
  · exact check968
  · exact check969
