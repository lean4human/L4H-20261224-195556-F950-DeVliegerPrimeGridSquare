import PlotPacked

private theorem check920 : Plot.rowCheck 920 = true := by decide +kernel

private theorem check921 : Plot.rowCheck 921 = true := by decide +kernel

private theorem check922 : Plot.rowCheck 922 = true := by decide +kernel

private theorem check923 : Plot.rowCheck 923 = true := by decide +kernel

private theorem check924 : Plot.rowCheck 924 = true := by decide +kernel

private theorem check925 : Plot.rowCheck 925 = true := by decide +kernel

private theorem check926 : Plot.rowCheck 926 = true := by decide +kernel

private theorem check927 : Plot.rowCheck 927 = true := by decide +kernel

private theorem check928 : Plot.rowCheck 928 = true := by decide +kernel

private theorem check929 : Plot.rowCheck 929 = true := by decide +kernel

theorem Plot.rowCert920 (i : ℕ) (lo : 920≤i) (hi : i<930) : Plot.rowCheck i = true := by
  have cases : i=920 ∨ i=921 ∨ i=922 ∨ i=923 ∨ i=924 ∨ i=925 ∨ i=926 ∨
    i=927 ∨ i=928 ∨ i=929 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check920
  · exact check921
  · exact check922
  · exact check923
  · exact check924
  · exact check925
  · exact check926
  · exact check927
  · exact check928
  · exact check929
