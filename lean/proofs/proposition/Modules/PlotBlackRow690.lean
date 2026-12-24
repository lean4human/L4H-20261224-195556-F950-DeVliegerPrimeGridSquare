import PlotPacked

private theorem check690 : Plot.rowCheck 690 = true := by decide +kernel

private theorem check691 : Plot.rowCheck 691 = true := by decide +kernel

private theorem check692 : Plot.rowCheck 692 = true := by decide +kernel

private theorem check693 : Plot.rowCheck 693 = true := by decide +kernel

private theorem check694 : Plot.rowCheck 694 = true := by decide +kernel

private theorem check695 : Plot.rowCheck 695 = true := by decide +kernel

private theorem check696 : Plot.rowCheck 696 = true := by decide +kernel

private theorem check697 : Plot.rowCheck 697 = true := by decide +kernel

private theorem check698 : Plot.rowCheck 698 = true := by decide +kernel

private theorem check699 : Plot.rowCheck 699 = true := by decide +kernel

theorem Plot.rowCert690 (i : ℕ) (lo : 690≤i) (hi : i<700) : Plot.rowCheck i = true := by
  have cases : i=690 ∨ i=691 ∨ i=692 ∨ i=693 ∨ i=694 ∨ i=695 ∨ i=696 ∨
    i=697 ∨ i=698 ∨ i=699 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check690
  · exact check691
  · exact check692
  · exact check693
  · exact check694
  · exact check695
  · exact check696
  · exact check697
  · exact check698
  · exact check699
