import PlotPacked

private theorem check940 : Plot.rowCheck 940 = true := by decide +kernel

private theorem check941 : Plot.rowCheck 941 = true := by decide +kernel

private theorem check942 : Plot.rowCheck 942 = true := by decide +kernel

private theorem check943 : Plot.rowCheck 943 = true := by decide +kernel

private theorem check944 : Plot.rowCheck 944 = true := by decide +kernel

private theorem check945 : Plot.rowCheck 945 = true := by decide +kernel

private theorem check946 : Plot.rowCheck 946 = true := by decide +kernel

private theorem check947 : Plot.rowCheck 947 = true := by decide +kernel

private theorem check948 : Plot.rowCheck 948 = true := by decide +kernel

private theorem check949 : Plot.rowCheck 949 = true := by decide +kernel

theorem Plot.rowCert940 (i : ℕ) (lo : 940≤i) (hi : i<950) : Plot.rowCheck i = true := by
  have cases : i=940 ∨ i=941 ∨ i=942 ∨ i=943 ∨ i=944 ∨ i=945 ∨ i=946 ∨
    i=947 ∨ i=948 ∨ i=949 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check940
  · exact check941
  · exact check942
  · exact check943
  · exact check944
  · exact check945
  · exact check946
  · exact check947
  · exact check948
  · exact check949
