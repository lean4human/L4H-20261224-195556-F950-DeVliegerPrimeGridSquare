import PlotPacked

private theorem check830 : Plot.rowCheck 830 = true := by decide +kernel

private theorem check831 : Plot.rowCheck 831 = true := by decide +kernel

private theorem check832 : Plot.rowCheck 832 = true := by decide +kernel

private theorem check833 : Plot.rowCheck 833 = true := by decide +kernel

private theorem check834 : Plot.rowCheck 834 = true := by decide +kernel

private theorem check835 : Plot.rowCheck 835 = true := by decide +kernel

private theorem check836 : Plot.rowCheck 836 = true := by decide +kernel

private theorem check837 : Plot.rowCheck 837 = true := by decide +kernel

private theorem check838 : Plot.rowCheck 838 = true := by decide +kernel

private theorem check839 : Plot.rowCheck 839 = true := by decide +kernel

theorem Plot.rowCert830 (i : ℕ) (lo : 830≤i) (hi : i<840) : Plot.rowCheck i = true := by
  have cases : i=830 ∨ i=831 ∨ i=832 ∨ i=833 ∨ i=834 ∨ i=835 ∨ i=836 ∨
    i=837 ∨ i=838 ∨ i=839 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check830
  · exact check831
  · exact check832
  · exact check833
  · exact check834
  · exact check835
  · exact check836
  · exact check837
  · exact check838
  · exact check839
