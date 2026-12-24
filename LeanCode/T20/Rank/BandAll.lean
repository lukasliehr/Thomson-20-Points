import T20.Rank.BandPart0000
import T20.Rank.BandPart0016
import T20.Rank.BandPart0032
import T20.Rank.BandPart0048
import T20.Rank.BandPart0064
import T20.Rank.BandPart0080
import T20.Rank.BandPart0096
import T20.Rank.BandPart0112
import T20.Rank.BandPart0128
import T20.Rank.BandPart0144
import T20.Rank.BandPart0160
import T20.Rank.BandPart0176
import T20.Rank.BandPart0192
import T20.Rank.BandPart0208
import T20.Rank.BandPart0224
import T20.Rank.BandPart0240
import T20.Rank.BandPart0256
import T20.Rank.BandPart0272
import T20.Rank.BandPart0288
import T20.Rank.BandPart0304
import T20.Rank.BandPart0320
import T20.Rank.BandPart0336
import T20.Rank.BandPart0352
import T20.Rank.BandPart0368
import T20.Rank.BandPart0384
import T20.Rank.BandPart0400
import T20.Rank.BandPart0416
import T20.Rank.BandPart0432
import T20.Rank.BandPart0448
import T20.Rank.BandPart0464
import T20.Rank.BandPart0480
import T20.Rank.BandPart0496
import T20.Rank.BandPart0512
import T20.Rank.BandPart0528
import T20.Rank.BandPart0544
import T20.Rank.BandPart0560
import T20.Rank.BandPart0576
import T20.Rank.BandPart0592
import T20.Rank.BandPart0608
import T20.Rank.BandPart0624
import T20.Rank.BandPart0640
import T20.Rank.BandPart0656
import T20.Rank.BandPart0672
import T20.Rank.BandPart0688
import T20.Rank.BandPart0704
import T20.Rank.BandPart0720
import T20.Rank.BandPart0736
import T20.Rank.BandPart0752
import T20.Rank.BandPart0768
import T20.Rank.BandPart0784
import T20.Rank.BandPart0800
import T20.Rank.BandPart0816
import T20.Rank.BandPart0832
import T20.Rank.BandPart0848
import T20.Rank.BandPart0864
import T20.Rank.BandPart0880
import T20.Rank.BandPart0896
import T20.Rank.BandPart0912
import T20.Rank.BandPart0928
import T20.Rank.BandPart0944
import T20.Rank.BandPart0960
import T20.Rank.BandPart0976
import T20.Rank.BandPart0992
import T20.Rank.BandPart1008
import T20.Rank.BandPart1024
import T20.Rank.BandPart1040
import T20.Rank.BandPart1056
import T20.Rank.BandPart1072
import T20.Rank.BandPart1088
import T20.Rank.BandPart1104
import T20.Rank.BandPart1120
import T20.Rank.BandPart1136
import T20.Rank.BandPart1152
import T20.Rank.BandPart1168
namespace T20.Rank.Bands
set_option maxHeartbeats 0
theorem all_entries (r : R) : ∀ p,priceBounds r p := by
  apply full_sound
  by_cases h37 : r.val < 592
  ·
    by_cases h18 : r.val < 288
    ·
      by_cases h9 : r.val < 144
      ·
        by_cases h4 : r.val < 64
        ·
          by_cases h2 : r.val < 32
          ·
            by_cases h1 : r.val < 16
            ·
              exact group0 r (by omega) (by omega)
            ·
              exact group16 r (by omega) (by omega)
          ·
            by_cases h3 : r.val < 48
            ·
              exact group32 r (by omega) (by omega)
            ·
              exact group48 r (by omega) (by omega)
        ·
          by_cases h6 : r.val < 96
          ·
            by_cases h5 : r.val < 80
            ·
              exact group64 r (by omega) (by omega)
            ·
              exact group80 r (by omega) (by omega)
          ·
            by_cases h7 : r.val < 112
            ·
              exact group96 r (by omega) (by omega)
            ·
              by_cases h8 : r.val < 128
              ·
                exact group112 r (by omega) (by omega)
              ·
                exact group128 r (by omega) (by omega)
      ·
        by_cases h13 : r.val < 208
        ·
          by_cases h11 : r.val < 176
          ·
            by_cases h10 : r.val < 160
            ·
              exact group144 r (by omega) (by omega)
            ·
              exact group160 r (by omega) (by omega)
          ·
            by_cases h12 : r.val < 192
            ·
              exact group176 r (by omega) (by omega)
            ·
              exact group192 r (by omega) (by omega)
        ·
          by_cases h15 : r.val < 240
          ·
            by_cases h14 : r.val < 224
            ·
              exact group208 r (by omega) (by omega)
            ·
              exact group224 r (by omega) (by omega)
          ·
            by_cases h16 : r.val < 256
            ·
              exact group240 r (by omega) (by omega)
            ·
              by_cases h17 : r.val < 272
              ·
                exact group256 r (by omega) (by omega)
              ·
                exact group272 r (by omega) (by omega)
    ·
      by_cases h27 : r.val < 432
      ·
        by_cases h22 : r.val < 352
        ·
          by_cases h20 : r.val < 320
          ·
            by_cases h19 : r.val < 304
            ·
              exact group288 r (by omega) (by omega)
            ·
              exact group304 r (by omega) (by omega)
          ·
            by_cases h21 : r.val < 336
            ·
              exact group320 r (by omega) (by omega)
            ·
              exact group336 r (by omega) (by omega)
        ·
          by_cases h24 : r.val < 384
          ·
            by_cases h23 : r.val < 368
            ·
              exact group352 r (by omega) (by omega)
            ·
              exact group368 r (by omega) (by omega)
          ·
            by_cases h25 : r.val < 400
            ·
              exact group384 r (by omega) (by omega)
            ·
              by_cases h26 : r.val < 416
              ·
                exact group400 r (by omega) (by omega)
              ·
                exact group416 r (by omega) (by omega)
      ·
        by_cases h32 : r.val < 512
        ·
          by_cases h29 : r.val < 464
          ·
            by_cases h28 : r.val < 448
            ·
              exact group432 r (by omega) (by omega)
            ·
              exact group448 r (by omega) (by omega)
          ·
            by_cases h30 : r.val < 480
            ·
              exact group464 r (by omega) (by omega)
            ·
              by_cases h31 : r.val < 496
              ·
                exact group480 r (by omega) (by omega)
              ·
                exact group496 r (by omega) (by omega)
        ·
          by_cases h34 : r.val < 544
          ·
            by_cases h33 : r.val < 528
            ·
              exact group512 r (by omega) (by omega)
            ·
              exact group528 r (by omega) (by omega)
          ·
            by_cases h35 : r.val < 560
            ·
              exact group544 r (by omega) (by omega)
            ·
              by_cases h36 : r.val < 576
              ·
                exact group560 r (by omega) (by omega)
              ·
                exact group576 r (by omega) (by omega)
  ·
    by_cases h55 : r.val < 880
    ·
      by_cases h46 : r.val < 736
      ·
        by_cases h41 : r.val < 656
        ·
          by_cases h39 : r.val < 624
          ·
            by_cases h38 : r.val < 608
            ·
              exact group592 r (by omega) (by omega)
            ·
              exact group608 r (by omega) (by omega)
          ·
            by_cases h40 : r.val < 640
            ·
              exact group624 r (by omega) (by omega)
            ·
              exact group640 r (by omega) (by omega)
        ·
          by_cases h43 : r.val < 688
          ·
            by_cases h42 : r.val < 672
            ·
              exact group656 r (by omega) (by omega)
            ·
              exact group672 r (by omega) (by omega)
          ·
            by_cases h44 : r.val < 704
            ·
              exact group688 r (by omega) (by omega)
            ·
              by_cases h45 : r.val < 720
              ·
                exact group704 r (by omega) (by omega)
              ·
                exact group720 r (by omega) (by omega)
      ·
        by_cases h50 : r.val < 800
        ·
          by_cases h48 : r.val < 768
          ·
            by_cases h47 : r.val < 752
            ·
              exact group736 r (by omega) (by omega)
            ·
              exact group752 r (by omega) (by omega)
          ·
            by_cases h49 : r.val < 784
            ·
              exact group768 r (by omega) (by omega)
            ·
              exact group784 r (by omega) (by omega)
        ·
          by_cases h52 : r.val < 832
          ·
            by_cases h51 : r.val < 816
            ·
              exact group800 r (by omega) (by omega)
            ·
              exact group816 r (by omega) (by omega)
          ·
            by_cases h53 : r.val < 848
            ·
              exact group832 r (by omega) (by omega)
            ·
              by_cases h54 : r.val < 864
              ·
                exact group848 r (by omega) (by omega)
              ·
                exact group864 r (by omega) (by omega)
    ·
      by_cases h64 : r.val < 1024
      ·
        by_cases h59 : r.val < 944
        ·
          by_cases h57 : r.val < 912
          ·
            by_cases h56 : r.val < 896
            ·
              exact group880 r (by omega) (by omega)
            ·
              exact group896 r (by omega) (by omega)
          ·
            by_cases h58 : r.val < 928
            ·
              exact group912 r (by omega) (by omega)
            ·
              exact group928 r (by omega) (by omega)
        ·
          by_cases h61 : r.val < 976
          ·
            by_cases h60 : r.val < 960
            ·
              exact group944 r (by omega) (by omega)
            ·
              exact group960 r (by omega) (by omega)
          ·
            by_cases h62 : r.val < 992
            ·
              exact group976 r (by omega) (by omega)
            ·
              by_cases h63 : r.val < 1008
              ·
                exact group992 r (by omega) (by omega)
              ·
                exact group1008 r (by omega) (by omega)
      ·
        by_cases h69 : r.val < 1104
        ·
          by_cases h66 : r.val < 1056
          ·
            by_cases h65 : r.val < 1040
            ·
              exact group1024 r (by omega) (by omega)
            ·
              exact group1040 r (by omega) (by omega)
          ·
            by_cases h67 : r.val < 1072
            ·
              exact group1056 r (by omega) (by omega)
            ·
              by_cases h68 : r.val < 1088
              ·
                exact group1072 r (by omega) (by omega)
              ·
                exact group1088 r (by omega) (by omega)
        ·
          by_cases h71 : r.val < 1136
          ·
            by_cases h70 : r.val < 1120
            ·
              exact group1104 r (by omega) (by omega)
            ·
              exact group1120 r (by omega) (by omega)
          ·
            by_cases h72 : r.val < 1152
            ·
              exact group1136 r (by omega) (by omega)
            ·
              by_cases h73 : r.val < 1168
              ·
                exact group1152 r (by omega) (by omega)
              ·
                exact group1168 r (by omega) (by omega)
#print axioms all_entries
end T20.Rank.Bands
