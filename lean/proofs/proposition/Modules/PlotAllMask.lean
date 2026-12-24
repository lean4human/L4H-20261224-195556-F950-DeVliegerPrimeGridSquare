import PlotMaskRow000
import PlotMaskRow010
import PlotMaskRow020
import PlotMaskRow030
import PlotMaskRow040
import PlotMaskRow050
import PlotMaskRow060
import PlotMaskRow070
import PlotMaskRow080
import PlotMaskRow090
import PlotMaskRow100
import PlotMaskRow110
import PlotMaskRow120
import PlotMaskRow130
import PlotMaskRow140
import PlotMaskRow150
import PlotMaskRow160
import PlotMaskRow170
import PlotMaskRow180
import PlotMaskRow190
import PlotMaskRow200
import PlotMaskRow210
import PlotMaskRow220
import PlotMaskRow230
import PlotMaskRow240
import PlotMaskRow250
import PlotMaskRow260

theorem Plot.allMask : Plot.MaskChecked := by
  intro i hi
  by_cases cut : i < 130
  · by_cases cut : i < 60
    · by_cases cut : i < 30
      · by_cases cut : i < 10
        · exact Plot.maskCert000 i (by omega) (by omega)
        · by_cases cut : i < 20
          · exact Plot.maskCert010 i (by omega) (by omega)
          · exact Plot.maskCert020 i (by omega) (by omega)
      · by_cases cut : i < 40
        · exact Plot.maskCert030 i (by omega) (by omega)
        · by_cases cut : i < 50
          · exact Plot.maskCert040 i (by omega) (by omega)
          · exact Plot.maskCert050 i (by omega) (by omega)
    · by_cases cut : i < 90
      · by_cases cut : i < 70
        · exact Plot.maskCert060 i (by omega) (by omega)
        · by_cases cut : i < 80
          · exact Plot.maskCert070 i (by omega) (by omega)
          · exact Plot.maskCert080 i (by omega) (by omega)
      · by_cases cut : i < 110
        · by_cases cut : i < 100
          · exact Plot.maskCert090 i (by omega) (by omega)
          · exact Plot.maskCert100 i (by omega) (by omega)
        · by_cases cut : i < 120
          · exact Plot.maskCert110 i (by omega) (by omega)
          · exact Plot.maskCert120 i (by omega) (by omega)
  · by_cases cut : i < 200
    · by_cases cut : i < 160
      · by_cases cut : i < 140
        · exact Plot.maskCert130 i (by omega) (by omega)
        · by_cases cut : i < 150
          · exact Plot.maskCert140 i (by omega) (by omega)
          · exact Plot.maskCert150 i (by omega) (by omega)
      · by_cases cut : i < 180
        · by_cases cut : i < 170
          · exact Plot.maskCert160 i (by omega) (by omega)
          · exact Plot.maskCert170 i (by omega) (by omega)
        · by_cases cut : i < 190
          · exact Plot.maskCert180 i (by omega) (by omega)
          · exact Plot.maskCert190 i (by omega) (by omega)
    · by_cases cut : i < 230
      · by_cases cut : i < 210
        · exact Plot.maskCert200 i (by omega) (by omega)
        · by_cases cut : i < 220
          · exact Plot.maskCert210 i (by omega) (by omega)
          · exact Plot.maskCert220 i (by omega) (by omega)
      · by_cases cut : i < 250
        · by_cases cut : i < 240
          · exact Plot.maskCert230 i (by omega) (by omega)
          · exact Plot.maskCert240 i (by omega) (by omega)
        · by_cases cut : i < 260
          · exact Plot.maskCert250 i (by omega) (by omega)
          · exact Plot.maskCert260 i (by omega) (by omega)
