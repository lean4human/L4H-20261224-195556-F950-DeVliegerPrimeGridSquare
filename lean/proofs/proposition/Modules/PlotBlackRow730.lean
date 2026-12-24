import PlotPacked

private theorem check730 : Plot.rowCheck 730 = true := by decide +kernel

private theorem check731 : Plot.rowCheck 731 = true := by decide +kernel

private theorem check732 : Plot.rowCheck 732 = true := by decide +kernel

private theorem check733 : Plot.rowCheck 733 = true := by decide +kernel

private theorem check734 : Plot.rowCheck 734 = true := by decide +kernel

private theorem check735 : Plot.rowCheck 735 = true := by decide +kernel

private theorem check736 : Plot.rowCheck 736 = true := by decide +kernel

private theorem check737 : Plot.rowCheck 737 = true := by decide +kernel

private theorem check738 : Plot.rowCheck 738 = true := by decide +kernel

private theorem check739 : Plot.rowCheck 739 = true := by decide +kernel

theorem Plot.rowCert730 (i : ℕ) (lo : 730≤i) (hi : i<740) : Plot.rowCheck i = true := by
  have cases : i=730 ∨ i=731 ∨ i=732 ∨ i=733 ∨ i=734 ∨ i=735 ∨ i=736 ∨
    i=737 ∨ i=738 ∨ i=739 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check730
  · exact check731
  · exact check732
  · exact check733
  · exact check734
  · exact check735
  · exact check736
  · exact check737
  · exact check738
  · exact check739
