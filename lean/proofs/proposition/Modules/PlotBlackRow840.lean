import PlotPacked

private theorem check840 : Plot.rowCheck 840 = true := by decide +kernel

private theorem check841 : Plot.rowCheck 841 = true := by decide +kernel

private theorem check842 : Plot.rowCheck 842 = true := by decide +kernel

private theorem check843 : Plot.rowCheck 843 = true := by decide +kernel

private theorem check844 : Plot.rowCheck 844 = true := by decide +kernel

private theorem check845 : Plot.rowCheck 845 = true := by decide +kernel

private theorem check846 : Plot.rowCheck 846 = true := by decide +kernel

private theorem check847 : Plot.rowCheck 847 = true := by decide +kernel

private theorem check848 : Plot.rowCheck 848 = true := by decide +kernel

private theorem check849 : Plot.rowCheck 849 = true := by decide +kernel

theorem Plot.rowCert840 (i : ℕ) (lo : 840≤i) (hi : i<850) : Plot.rowCheck i = true := by
  have cases : i=840 ∨ i=841 ∨ i=842 ∨ i=843 ∨ i=844 ∨ i=845 ∨ i=846 ∨
    i=847 ∨ i=848 ∨ i=849 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check840
  · exact check841
  · exact check842
  · exact check843
  · exact check844
  · exact check845
  · exact check846
  · exact check847
  · exact check848
  · exact check849
