import Target
import PlotRowsProof
import PlotAllPrime
import PlotAllMask
import PlotAllRows

theorem wishpool_solution : wishpool_target_prop :=
  Plot.exact_if_checked Plot.allRows Plot.allMask PlotSegment.allChecked
