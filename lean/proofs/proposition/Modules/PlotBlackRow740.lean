import PlotPacked

private theorem check740 : Plot.rowCheck 740 = true := by decide +kernel

private theorem check741 : Plot.rowCheck 741 = true := by decide +kernel

private theorem check742 : Plot.rowCheck 742 = true := by decide +kernel

private theorem check743 : Plot.rowCheck 743 = true := by decide +kernel

private theorem check744 : Plot.rowCheck 744 = true := by decide +kernel

private theorem check745 : Plot.rowCheck 745 = true := by decide +kernel

private theorem check746 : Plot.rowCheck 746 = true := by decide +kernel

private theorem check747 : Plot.rowCheck 747 = true := by decide +kernel

private theorem check748 : Plot.rowCheck 748 = true := by decide +kernel

private theorem check749 : Plot.rowCheck 749 = true := by decide +kernel

theorem Plot.rowCert740 (i : ℕ) (lo : 740≤i) (hi : i<750) : Plot.rowCheck i = true := by
  have cases : i=740 ∨ i=741 ∨ i=742 ∨ i=743 ∨ i=744 ∨ i=745 ∨ i=746 ∨
    i=747 ∨ i=748 ∨ i=749 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check740
  · exact check741
  · exact check742
  · exact check743
  · exact check744
  · exact check745
  · exact check746
  · exact check747
  · exact check748
  · exact check749
