import PlotPacked

private theorem check790 : Plot.rowCheck 790 = true := by decide +kernel

private theorem check791 : Plot.rowCheck 791 = true := by decide +kernel

private theorem check792 : Plot.rowCheck 792 = true := by decide +kernel

private theorem check793 : Plot.rowCheck 793 = true := by decide +kernel

private theorem check794 : Plot.rowCheck 794 = true := by decide +kernel

private theorem check795 : Plot.rowCheck 795 = true := by decide +kernel

private theorem check796 : Plot.rowCheck 796 = true := by decide +kernel

private theorem check797 : Plot.rowCheck 797 = true := by decide +kernel

private theorem check798 : Plot.rowCheck 798 = true := by decide +kernel

private theorem check799 : Plot.rowCheck 799 = true := by decide +kernel

theorem Plot.rowCert790 (i : ℕ) (lo : 790≤i) (hi : i<800) : Plot.rowCheck i = true := by
  have cases : i=790 ∨ i=791 ∨ i=792 ∨ i=793 ∨ i=794 ∨ i=795 ∨ i=796 ∨
    i=797 ∨ i=798 ∨ i=799 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check790
  · exact check791
  · exact check792
  · exact check793
  · exact check794
  · exact check795
  · exact check796
  · exact check797
  · exact check798
  · exact check799
