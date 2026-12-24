import PlotPacked

private theorem check750 : Plot.rowCheck 750 = true := by decide +kernel

private theorem check751 : Plot.rowCheck 751 = true := by decide +kernel

private theorem check752 : Plot.rowCheck 752 = true := by decide +kernel

private theorem check753 : Plot.rowCheck 753 = true := by decide +kernel

private theorem check754 : Plot.rowCheck 754 = true := by decide +kernel

private theorem check755 : Plot.rowCheck 755 = true := by decide +kernel

private theorem check756 : Plot.rowCheck 756 = true := by decide +kernel

private theorem check757 : Plot.rowCheck 757 = true := by decide +kernel

private theorem check758 : Plot.rowCheck 758 = true := by decide +kernel

private theorem check759 : Plot.rowCheck 759 = true := by decide +kernel

theorem Plot.rowCert750 (i : ℕ) (lo : 750≤i) (hi : i<760) : Plot.rowCheck i = true := by
  have cases : i=750 ∨ i=751 ∨ i=752 ∨ i=753 ∨ i=754 ∨ i=755 ∨ i=756 ∨
    i=757 ∨ i=758 ∨ i=759 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check750
  · exact check751
  · exact check752
  · exact check753
  · exact check754
  · exact check755
  · exact check756
  · exact check757
  · exact check758
  · exact check759
