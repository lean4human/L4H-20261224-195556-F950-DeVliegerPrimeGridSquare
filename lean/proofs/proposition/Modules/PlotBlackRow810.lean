import PlotPacked

private theorem check810 : Plot.rowCheck 810 = true := by decide +kernel

private theorem check811 : Plot.rowCheck 811 = true := by decide +kernel

private theorem check812 : Plot.rowCheck 812 = true := by decide +kernel

private theorem check813 : Plot.rowCheck 813 = true := by decide +kernel

private theorem check814 : Plot.rowCheck 814 = true := by decide +kernel

private theorem check815 : Plot.rowCheck 815 = true := by decide +kernel

private theorem check816 : Plot.rowCheck 816 = true := by decide +kernel

private theorem check817 : Plot.rowCheck 817 = true := by decide +kernel

private theorem check818 : Plot.rowCheck 818 = true := by decide +kernel

private theorem check819 : Plot.rowCheck 819 = true := by decide +kernel

theorem Plot.rowCert810 (i : ℕ) (lo : 810≤i) (hi : i<820) : Plot.rowCheck i = true := by
  have cases : i=810 ∨ i=811 ∨ i=812 ∨ i=813 ∨ i=814 ∨ i=815 ∨ i=816 ∨
    i=817 ∨ i=818 ∨ i=819 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check810
  · exact check811
  · exact check812
  · exact check813
  · exact check814
  · exact check815
  · exact check816
  · exact check817
  · exact check818
  · exact check819
