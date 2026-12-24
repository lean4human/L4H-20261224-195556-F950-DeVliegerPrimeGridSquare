import PlotPacked

private theorem check820 : Plot.rowCheck 820 = true := by decide +kernel

private theorem check821 : Plot.rowCheck 821 = true := by decide +kernel

private theorem check822 : Plot.rowCheck 822 = true := by decide +kernel

private theorem check823 : Plot.rowCheck 823 = true := by decide +kernel

private theorem check824 : Plot.rowCheck 824 = true := by decide +kernel

private theorem check825 : Plot.rowCheck 825 = true := by decide +kernel

private theorem check826 : Plot.rowCheck 826 = true := by decide +kernel

private theorem check827 : Plot.rowCheck 827 = true := by decide +kernel

private theorem check828 : Plot.rowCheck 828 = true := by decide +kernel

private theorem check829 : Plot.rowCheck 829 = true := by decide +kernel

theorem Plot.rowCert820 (i : ℕ) (lo : 820≤i) (hi : i<830) : Plot.rowCheck i = true := by
  have cases : i=820 ∨ i=821 ∨ i=822 ∨ i=823 ∨ i=824 ∨ i=825 ∨ i=826 ∨
    i=827 ∨ i=828 ∨ i=829 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check820
  · exact check821
  · exact check822
  · exact check823
  · exact check824
  · exact check825
  · exact check826
  · exact check827
  · exact check828
  · exact check829
