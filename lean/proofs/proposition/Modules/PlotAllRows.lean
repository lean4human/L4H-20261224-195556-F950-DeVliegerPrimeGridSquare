import PlotRowsProof
import PlotBlackRow000
import PlotBlackRow010
import PlotBlackRow020
import PlotBlackRow030
import PlotBlackRow040
import PlotBlackRow050
import PlotBlackRow060
import PlotBlackRow070
import PlotBlackRow080
import PlotBlackRow090
import PlotBlackRow100
import PlotBlackRow110
import PlotBlackRow120
import PlotBlackRow130
import PlotBlackRow140
import PlotBlackRow150
import PlotBlackRow160
import PlotBlackRow170
import PlotBlackRow180
import PlotBlackRow190
import PlotBlackRow200
import PlotBlackRow210
import PlotBlackRow220
import PlotBlackRow230
import PlotBlackRow240
import PlotBlackRow250
import PlotBlackRow260
import PlotBlackRow270
import PlotBlackRow280
import PlotBlackRow290
import PlotBlackRow300
import PlotBlackRow310
import PlotBlackRow320
import PlotBlackRow330
import PlotBlackRow340
import PlotBlackRow350
import PlotBlackRow360
import PlotBlackRow370
import PlotBlackRow380
import PlotBlackRow390
import PlotBlackRow400
import PlotBlackRow410
import PlotBlackRow420
import PlotBlackRow430
import PlotBlackRow440
import PlotBlackRow450
import PlotBlackRow460
import PlotBlackRow470
import PlotBlackRow480
import PlotBlackRow490
import PlotBlackRow500
import PlotBlackRow510
import PlotBlackRow520
import PlotBlackRow530
import PlotBlackRow540
import PlotBlackRow550
import PlotBlackRow560
import PlotBlackRow570
import PlotBlackRow580
import PlotBlackRow590
import PlotBlackRow600
import PlotBlackRow610
import PlotBlackRow620
import PlotBlackRow630
import PlotBlackRow640
import PlotBlackRow650
import PlotBlackRow660
import PlotBlackRow670
import PlotBlackRow680
import PlotBlackRow690
import PlotBlackRow700
import PlotBlackRow710
import PlotBlackRow720
import PlotBlackRow730
import PlotBlackRow740
import PlotBlackRow750
import PlotBlackRow760
import PlotBlackRow770
import PlotBlackRow780
import PlotBlackRow790
import PlotBlackRow800
import PlotBlackRow810
import PlotBlackRow820
import PlotBlackRow830
import PlotBlackRow840
import PlotBlackRow850
import PlotBlackRow860
import PlotBlackRow870
import PlotBlackRow880
import PlotBlackRow890
import PlotBlackRow900
import PlotBlackRow910
import PlotBlackRow920
import PlotBlackRow930
import PlotBlackRow940
import PlotBlackRow950
import PlotBlackRow960
import PlotBlackRow970
import PlotBlackRow980
import PlotBlackRow990

theorem Plot.allRows : Plot.RowsChecked := by
  intro i hi
  by_cases cut : i < 500
  · by_cases cut : i < 250
    · by_cases cut : i < 120
      · by_cases cut : i < 60
        · by_cases cut : i < 30
          · by_cases cut : i < 10
            · exact Plot.rowCert000 i (by omega) (by omega)
            · by_cases cut : i < 20
              · exact Plot.rowCert010 i (by omega) (by omega)
              · exact Plot.rowCert020 i (by omega) (by omega)
          · by_cases cut : i < 40
            · exact Plot.rowCert030 i (by omega) (by omega)
            · by_cases cut : i < 50
              · exact Plot.rowCert040 i (by omega) (by omega)
              · exact Plot.rowCert050 i (by omega) (by omega)
        · by_cases cut : i < 90
          · by_cases cut : i < 70
            · exact Plot.rowCert060 i (by omega) (by omega)
            · by_cases cut : i < 80
              · exact Plot.rowCert070 i (by omega) (by omega)
              · exact Plot.rowCert080 i (by omega) (by omega)
          · by_cases cut : i < 100
            · exact Plot.rowCert090 i (by omega) (by omega)
            · by_cases cut : i < 110
              · exact Plot.rowCert100 i (by omega) (by omega)
              · exact Plot.rowCert110 i (by omega) (by omega)
      · by_cases cut : i < 180
        · by_cases cut : i < 150
          · by_cases cut : i < 130
            · exact Plot.rowCert120 i (by omega) (by omega)
            · by_cases cut : i < 140
              · exact Plot.rowCert130 i (by omega) (by omega)
              · exact Plot.rowCert140 i (by omega) (by omega)
          · by_cases cut : i < 160
            · exact Plot.rowCert150 i (by omega) (by omega)
            · by_cases cut : i < 170
              · exact Plot.rowCert160 i (by omega) (by omega)
              · exact Plot.rowCert170 i (by omega) (by omega)
        · by_cases cut : i < 210
          · by_cases cut : i < 190
            · exact Plot.rowCert180 i (by omega) (by omega)
            · by_cases cut : i < 200
              · exact Plot.rowCert190 i (by omega) (by omega)
              · exact Plot.rowCert200 i (by omega) (by omega)
          · by_cases cut : i < 230
            · by_cases cut : i < 220
              · exact Plot.rowCert210 i (by omega) (by omega)
              · exact Plot.rowCert220 i (by omega) (by omega)
            · by_cases cut : i < 240
              · exact Plot.rowCert230 i (by omega) (by omega)
              · exact Plot.rowCert240 i (by omega) (by omega)
    · by_cases cut : i < 370
      · by_cases cut : i < 310
        · by_cases cut : i < 280
          · by_cases cut : i < 260
            · exact Plot.rowCert250 i (by omega) (by omega)
            · by_cases cut : i < 270
              · exact Plot.rowCert260 i (by omega) (by omega)
              · exact Plot.rowCert270 i (by omega) (by omega)
          · by_cases cut : i < 290
            · exact Plot.rowCert280 i (by omega) (by omega)
            · by_cases cut : i < 300
              · exact Plot.rowCert290 i (by omega) (by omega)
              · exact Plot.rowCert300 i (by omega) (by omega)
        · by_cases cut : i < 340
          · by_cases cut : i < 320
            · exact Plot.rowCert310 i (by omega) (by omega)
            · by_cases cut : i < 330
              · exact Plot.rowCert320 i (by omega) (by omega)
              · exact Plot.rowCert330 i (by omega) (by omega)
          · by_cases cut : i < 350
            · exact Plot.rowCert340 i (by omega) (by omega)
            · by_cases cut : i < 360
              · exact Plot.rowCert350 i (by omega) (by omega)
              · exact Plot.rowCert360 i (by omega) (by omega)
      · by_cases cut : i < 430
        · by_cases cut : i < 400
          · by_cases cut : i < 380
            · exact Plot.rowCert370 i (by omega) (by omega)
            · by_cases cut : i < 390
              · exact Plot.rowCert380 i (by omega) (by omega)
              · exact Plot.rowCert390 i (by omega) (by omega)
          · by_cases cut : i < 410
            · exact Plot.rowCert400 i (by omega) (by omega)
            · by_cases cut : i < 420
              · exact Plot.rowCert410 i (by omega) (by omega)
              · exact Plot.rowCert420 i (by omega) (by omega)
        · by_cases cut : i < 460
          · by_cases cut : i < 440
            · exact Plot.rowCert430 i (by omega) (by omega)
            · by_cases cut : i < 450
              · exact Plot.rowCert440 i (by omega) (by omega)
              · exact Plot.rowCert450 i (by omega) (by omega)
          · by_cases cut : i < 480
            · by_cases cut : i < 470
              · exact Plot.rowCert460 i (by omega) (by omega)
              · exact Plot.rowCert470 i (by omega) (by omega)
            · by_cases cut : i < 490
              · exact Plot.rowCert480 i (by omega) (by omega)
              · exact Plot.rowCert490 i (by omega) (by omega)
  · by_cases cut : i < 750
    · by_cases cut : i < 620
      · by_cases cut : i < 560
        · by_cases cut : i < 530
          · by_cases cut : i < 510
            · exact Plot.rowCert500 i (by omega) (by omega)
            · by_cases cut : i < 520
              · exact Plot.rowCert510 i (by omega) (by omega)
              · exact Plot.rowCert520 i (by omega) (by omega)
          · by_cases cut : i < 540
            · exact Plot.rowCert530 i (by omega) (by omega)
            · by_cases cut : i < 550
              · exact Plot.rowCert540 i (by omega) (by omega)
              · exact Plot.rowCert550 i (by omega) (by omega)
        · by_cases cut : i < 590
          · by_cases cut : i < 570
            · exact Plot.rowCert560 i (by omega) (by omega)
            · by_cases cut : i < 580
              · exact Plot.rowCert570 i (by omega) (by omega)
              · exact Plot.rowCert580 i (by omega) (by omega)
          · by_cases cut : i < 600
            · exact Plot.rowCert590 i (by omega) (by omega)
            · by_cases cut : i < 610
              · exact Plot.rowCert600 i (by omega) (by omega)
              · exact Plot.rowCert610 i (by omega) (by omega)
      · by_cases cut : i < 680
        · by_cases cut : i < 650
          · by_cases cut : i < 630
            · exact Plot.rowCert620 i (by omega) (by omega)
            · by_cases cut : i < 640
              · exact Plot.rowCert630 i (by omega) (by omega)
              · exact Plot.rowCert640 i (by omega) (by omega)
          · by_cases cut : i < 660
            · exact Plot.rowCert650 i (by omega) (by omega)
            · by_cases cut : i < 670
              · exact Plot.rowCert660 i (by omega) (by omega)
              · exact Plot.rowCert670 i (by omega) (by omega)
        · by_cases cut : i < 710
          · by_cases cut : i < 690
            · exact Plot.rowCert680 i (by omega) (by omega)
            · by_cases cut : i < 700
              · exact Plot.rowCert690 i (by omega) (by omega)
              · exact Plot.rowCert700 i (by omega) (by omega)
          · by_cases cut : i < 730
            · by_cases cut : i < 720
              · exact Plot.rowCert710 i (by omega) (by omega)
              · exact Plot.rowCert720 i (by omega) (by omega)
            · by_cases cut : i < 740
              · exact Plot.rowCert730 i (by omega) (by omega)
              · exact Plot.rowCert740 i (by omega) (by omega)
    · by_cases cut : i < 870
      · by_cases cut : i < 810
        · by_cases cut : i < 780
          · by_cases cut : i < 760
            · exact Plot.rowCert750 i (by omega) (by omega)
            · by_cases cut : i < 770
              · exact Plot.rowCert760 i (by omega) (by omega)
              · exact Plot.rowCert770 i (by omega) (by omega)
          · by_cases cut : i < 790
            · exact Plot.rowCert780 i (by omega) (by omega)
            · by_cases cut : i < 800
              · exact Plot.rowCert790 i (by omega) (by omega)
              · exact Plot.rowCert800 i (by omega) (by omega)
        · by_cases cut : i < 840
          · by_cases cut : i < 820
            · exact Plot.rowCert810 i (by omega) (by omega)
            · by_cases cut : i < 830
              · exact Plot.rowCert820 i (by omega) (by omega)
              · exact Plot.rowCert830 i (by omega) (by omega)
          · by_cases cut : i < 850
            · exact Plot.rowCert840 i (by omega) (by omega)
            · by_cases cut : i < 860
              · exact Plot.rowCert850 i (by omega) (by omega)
              · exact Plot.rowCert860 i (by omega) (by omega)
      · by_cases cut : i < 930
        · by_cases cut : i < 900
          · by_cases cut : i < 880
            · exact Plot.rowCert870 i (by omega) (by omega)
            · by_cases cut : i < 890
              · exact Plot.rowCert880 i (by omega) (by omega)
              · exact Plot.rowCert890 i (by omega) (by omega)
          · by_cases cut : i < 910
            · exact Plot.rowCert900 i (by omega) (by omega)
            · by_cases cut : i < 920
              · exact Plot.rowCert910 i (by omega) (by omega)
              · exact Plot.rowCert920 i (by omega) (by omega)
        · by_cases cut : i < 960
          · by_cases cut : i < 940
            · exact Plot.rowCert930 i (by omega) (by omega)
            · by_cases cut : i < 950
              · exact Plot.rowCert940 i (by omega) (by omega)
              · exact Plot.rowCert950 i (by omega) (by omega)
          · by_cases cut : i < 980
            · by_cases cut : i < 970
              · exact Plot.rowCert960 i (by omega) (by omega)
              · exact Plot.rowCert970 i (by omega) (by omega)
            · by_cases cut : i < 990
              · exact Plot.rowCert980 i (by omega) (by omega)
              · exact Plot.rowCert990 i (by omega) (by omega)
