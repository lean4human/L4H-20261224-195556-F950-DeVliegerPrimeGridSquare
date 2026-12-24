import PlotPacked

private theorem check770 : Plot.rowCheck 770 = true := by decide +kernel

private theorem check771 : Plot.rowCheck 771 = true := by decide +kernel

private theorem check772 : Plot.rowCheck 772 = true := by decide +kernel

private theorem check773 : Plot.rowCheck 773 = true := by decide +kernel

private theorem check774 : Plot.rowCheck 774 = true := by decide +kernel

private theorem check775 : Plot.rowCheck 775 = true := by decide +kernel

private theorem check776 : Plot.rowCheck 776 = true := by decide +kernel

private theorem check777 : Plot.rowCheck 777 = true := by decide +kernel

private theorem check778 : Plot.rowCheck 778 = true := by decide +kernel

private theorem check779 : Plot.rowCheck 779 = true := by decide +kernel

theorem Plot.rowCert770 (i : ℕ) (lo : 770≤i) (hi : i<780) : Plot.rowCheck i = true := by
  have cases : i=770 ∨ i=771 ∨ i=772 ∨ i=773 ∨ i=774 ∨ i=775 ∨ i=776 ∨
    i=777 ∨ i=778 ∨ i=779 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check770
  · exact check771
  · exact check772
  · exact check773
  · exact check774
  · exact check775
  · exact check776
  · exact check777
  · exact check778
  · exact check779
