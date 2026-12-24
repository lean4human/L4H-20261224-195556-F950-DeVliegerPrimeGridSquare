import PlotBlocks000
import PlotBlocks010
import PlotBlocks020
import PlotBlocks030
import PlotBlocks040
import PlotBlocks050
import PlotBlocks060
import PlotBlocks070
import PlotBlocks080
import PlotBlocks090
import PlotBlocks100
import PlotBlocks110
import PlotBlocks120

theorem PlotSegment.allChecked : PlotSegment.CheckedChunks := by
  intro i hi
  by_cases cut : i < 60
  · by_cases cut : i < 30
    · by_cases cut : i < 10
      · exact PlotSegment.checked000 i (by omega) (by omega)
      · by_cases cut : i < 20
        · exact PlotSegment.checked010 i (by omega) (by omega)
        · exact PlotSegment.checked020 i (by omega) (by omega)
    · by_cases cut : i < 40
      · exact PlotSegment.checked030 i (by omega) (by omega)
      · by_cases cut : i < 50
        · exact PlotSegment.checked040 i (by omega) (by omega)
        · exact PlotSegment.checked050 i (by omega) (by omega)
  · by_cases cut : i < 90
    · by_cases cut : i < 70
      · exact PlotSegment.checked060 i (by omega) (by omega)
      · by_cases cut : i < 80
        · exact PlotSegment.checked070 i (by omega) (by omega)
        · exact PlotSegment.checked080 i (by omega) (by omega)
    · by_cases cut : i < 110
      · by_cases cut : i < 100
        · exact PlotSegment.checked090 i (by omega) (by omega)
        · exact PlotSegment.checked100 i (by omega) (by omega)
      · by_cases cut : i < 120
        · exact PlotSegment.checked110 i (by omega) (by omega)
        · exact PlotSegment.checked120 i (by omega) (by omega)
