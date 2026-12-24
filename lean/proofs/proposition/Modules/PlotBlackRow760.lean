import PlotPacked

private theorem check760 : Plot.rowCheck 760 = true := by decide +kernel

private theorem check761 : Plot.rowCheck 761 = true := by decide +kernel

private theorem check762 : Plot.rowCheck 762 = true := by decide +kernel

private theorem check763 : Plot.rowCheck 763 = true := by decide +kernel

private theorem check764 : Plot.rowCheck 764 = true := by decide +kernel

private theorem check765 : Plot.rowCheck 765 = true := by decide +kernel

private theorem check766 : Plot.rowCheck 766 = true := by decide +kernel

private theorem check767 : Plot.rowCheck 767 = true := by decide +kernel

private theorem check768 : Plot.rowCheck 768 = true := by decide +kernel

private theorem check769 : Plot.rowCheck 769 = true := by decide +kernel

theorem Plot.rowCert760 (i : ℕ) (lo : 760≤i) (hi : i<770) : Plot.rowCheck i = true := by
  have cases : i=760 ∨ i=761 ∨ i=762 ∨ i=763 ∨ i=764 ∨ i=765 ∨ i=766 ∨
    i=767 ∨ i=768 ∨ i=769 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check760
  · exact check761
  · exact check762
  · exact check763
  · exact check764
  · exact check765
  · exact check766
  · exact check767
  · exact check768
  · exact check769
