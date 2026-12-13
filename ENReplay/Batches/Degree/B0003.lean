module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import EN.Certificate.ReplayMin.Minimum2

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3808070419232239766612777261831102095) 48576533260022579878717058408018608128, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00756, maskMove0), (EN.Certificate.SharedKeys.v03873, maskMove1), (EN.Certificate.SharedKeys.v03967, maskMove2), (EN.Certificate.SharedKeys.v04492, maskMove3), (EN.Certificate.SharedKeys.v04560, maskMove4), (EN.Certificate.SharedKeys.v04990, maskMove5), (EN.Certificate.SharedKeys.v05213, maskMove6), (EN.Certificate.SharedKeys.v06207, maskMove7), (EN.Certificate.SharedKeys.v06459, maskMove8), (EN.Certificate.SharedKeys.v04990, maskMove9), (EN.Certificate.SharedKeys.v05213, maskMove10), (EN.Certificate.SharedKeys.v06207, maskMove11), (EN.Certificate.SharedKeys.v06459, maskMove12), (EN.Certificate.SharedKeys.v07407, maskMove13), (EN.Certificate.SharedKeys.v07497, maskMove14), (EN.Certificate.SharedKeys.v07822, maskMove15), (EN.Certificate.SharedKeys.v08022, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-79805735549474400139605929451871) 5270891195748977851423291927953408, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00753, maskMove0), (EN.Certificate.SharedKeys.v03897, maskMove17), (EN.Certificate.SharedKeys.v04068, maskMove18), (EN.Certificate.SharedKeys.v04492, maskMove3), (EN.Certificate.SharedKeys.v04560, maskMove4), (EN.Certificate.SharedKeys.v05409, maskMove19), (EN.Certificate.SharedKeys.v05539, maskMove20), (EN.Certificate.SharedKeys.v06207, maskMove7), (EN.Certificate.SharedKeys.v06459, maskMove8), (EN.Certificate.SharedKeys.v05409, maskMove21), (EN.Certificate.SharedKeys.v05539, maskMove22), (EN.Certificate.SharedKeys.v06207, maskMove11), (EN.Certificate.SharedKeys.v06459, maskMove12), (EN.Certificate.SharedKeys.v07564, maskMove23), (EN.Certificate.SharedKeys.v07648, maskMove24), (EN.Certificate.SharedKeys.v07822, maskMove15), (EN.Certificate.SharedKeys.v08022, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3106525) 67108864, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00750, maskMove25), (EN.Certificate.SharedKeys.v04694, maskMove26), (EN.Certificate.SharedKeys.v04751, maskMove27), (EN.Certificate.SharedKeys.v04990, maskMove5), (EN.Certificate.SharedKeys.v05213, maskMove6), (EN.Certificate.SharedKeys.v05409, maskMove19), (EN.Certificate.SharedKeys.v05539, maskMove20), (EN.Certificate.SharedKeys.v06207, maskMove7), (EN.Certificate.SharedKeys.v06459, maskMove8), (EN.Certificate.SharedKeys.v07011, maskMove28), (EN.Certificate.SharedKeys.v07129, maskMove29), (EN.Certificate.SharedKeys.v07407, maskMove13), (EN.Certificate.SharedKeys.v07497, maskMove14), (EN.Certificate.SharedKeys.v07564, maskMove23), (EN.Certificate.SharedKeys.v07648, maskMove24), (EN.Certificate.SharedKeys.v07822, maskMove15), (EN.Certificate.SharedKeys.v08022, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3106525) 67108864, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3270317) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, maskMove30), (EN.Certificate.SharedKeys.v00153, maskMove31), (EN.Certificate.SharedKeys.v00349, maskMove32), (EN.Certificate.SharedKeys.v00354, maskMove33), (EN.Certificate.SharedKeys.v00624, maskMove34)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1245289) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00058, maskMove30), (EN.Certificate.SharedKeys.v00206, maskMove35), (EN.Certificate.SharedKeys.v00354, maskMove33), (EN.Certificate.SharedKeys.v00503, maskMove36), (EN.Certificate.SharedKeys.v00624, maskMove34)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3669041) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00060, maskMove30), (EN.Certificate.SharedKeys.v00201, maskMove37), (EN.Certificate.SharedKeys.v00349, maskMove32), (EN.Certificate.SharedKeys.v00503, maskMove36), (EN.Certificate.SharedKeys.v00624, maskMove34)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (3197829) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00210, maskMove38), (EN.Certificate.SharedKeys.v00780, maskMove0), (EN.Certificate.SharedKeys.v01156, maskMove39), (EN.Certificate.SharedKeys.v01324, maskMove40), (EN.Certificate.SharedKeys.v02080, maskMove41), (EN.Certificate.SharedKeys.v01874, maskMove42), (EN.Certificate.SharedKeys.v02117, maskMove43), (EN.Certificate.SharedKeys.v02656, maskMove44), (EN.Certificate.SharedKeys.v03044, maskMove45)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4353093) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00206, maskMove38), (EN.Certificate.SharedKeys.v00793, maskMove46), (EN.Certificate.SharedKeys.v01156, maskMove39), (EN.Certificate.SharedKeys.v01859, maskMove47), (EN.Certificate.SharedKeys.v02080, maskMove41), (EN.Certificate.SharedKeys.v01336, maskMove48), (EN.Certificate.SharedKeys.v02117, maskMove43), (EN.Certificate.SharedKeys.v02699, maskMove49), (EN.Certificate.SharedKeys.v03044, maskMove45)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1922205) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00203, maskMove38), (EN.Certificate.SharedKeys.v01033, maskMove50), (EN.Certificate.SharedKeys.v01324, maskMove40), (EN.Certificate.SharedKeys.v01859, maskMove47), (EN.Certificate.SharedKeys.v02080, maskMove41), (EN.Certificate.SharedKeys.v02535, maskMove51), (EN.Certificate.SharedKeys.v02656, maskMove44), (EN.Certificate.SharedKeys.v02699, maskMove49), (EN.Certificate.SharedKeys.v03044, maskMove45)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (5223205) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00201, maskMove38), (EN.Certificate.SharedKeys.v01043, maskMove52), (EN.Certificate.SharedKeys.v01874, maskMove42), (EN.Certificate.SharedKeys.v01336, maskMove48), (EN.Certificate.SharedKeys.v02117, maskMove43), (EN.Certificate.SharedKeys.v02535, maskMove51), (EN.Certificate.SharedKeys.v02656, maskMove44), (EN.Certificate.SharedKeys.v02699, maskMove49), (EN.Certificate.SharedKeys.v03044, maskMove45)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (12871523) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00153, maskMove31), (EN.Certificate.SharedKeys.v00741, maskMove53), (EN.Certificate.SharedKeys.v00907, maskMove54), (EN.Certificate.SharedKeys.v00914, maskMove55), (EN.Certificate.SharedKeys.v01544, maskMove56), (EN.Certificate.SharedKeys.v00958, maskMove57), (EN.Certificate.SharedKeys.v01558, maskMove58), (EN.Certificate.SharedKeys.v01563, maskMove59), (EN.Certificate.SharedKeys.v01794, maskMove60)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (8593921) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00144, maskMove31), (EN.Certificate.SharedKeys.v00775, maskMove61), (EN.Certificate.SharedKeys.v00914, maskMove55), (EN.Certificate.SharedKeys.v01296, maskMove62), (EN.Certificate.SharedKeys.v01544, maskMove56), (EN.Certificate.SharedKeys.v01315, maskMove63), (EN.Certificate.SharedKeys.v01563, maskMove59), (EN.Certificate.SharedKeys.v01713, maskMove64), (EN.Certificate.SharedKeys.v01794, maskMove60)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (678575) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00147, maskMove31), (EN.Certificate.SharedKeys.v00768, maskMove65), (EN.Certificate.SharedKeys.v00907, maskMove54), (EN.Certificate.SharedKeys.v01296, maskMove62), (EN.Certificate.SharedKeys.v01544, maskMove56), (EN.Certificate.SharedKeys.v01310, maskMove66), (EN.Certificate.SharedKeys.v01558, maskMove58), (EN.Certificate.SharedKeys.v01713, maskMove64), (EN.Certificate.SharedKeys.v01794, maskMove60)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (277399) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00142, maskMove31), (EN.Certificate.SharedKeys.v00824, maskMove67), (EN.Certificate.SharedKeys.v00958, maskMove57), (EN.Certificate.SharedKeys.v01310, maskMove66), (EN.Certificate.SharedKeys.v01558, maskMove58), (EN.Certificate.SharedKeys.v01315, maskMove63), (EN.Certificate.SharedKeys.v01563, maskMove59), (EN.Certificate.SharedKeys.v01713, maskMove64), (EN.Certificate.SharedKeys.v01794, maskMove60)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-538626130969268900381906989429997713) 6928187166872959493434445777785061376, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00780, maskMove0), (EN.Certificate.SharedKeys.v03800, maskMove68), (EN.Certificate.SharedKeys.v03979, maskMove2), (EN.Certificate.SharedKeys.v04079, maskMove18), (EN.Certificate.SharedKeys.v04571, maskMove4), (EN.Certificate.SharedKeys.v04757, maskMove27), (EN.Certificate.SharedKeys.v05227, maskMove6), (EN.Certificate.SharedKeys.v05546, maskMove20), (EN.Certificate.SharedKeys.v06466, maskMove8), (EN.Certificate.SharedKeys.v04764, maskMove69), (EN.Certificate.SharedKeys.v05234, maskMove10), (EN.Certificate.SharedKeys.v05553, maskMove22), (EN.Certificate.SharedKeys.v06473, maskMove12), (EN.Certificate.SharedKeys.v07135, maskMove29), (EN.Certificate.SharedKeys.v07503, maskMove14), (EN.Certificate.SharedKeys.v07654, maskMove24), (EN.Certificate.SharedKeys.v08028, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-100662140055399327774719649986103085) 13856374333745918986868891555570122752, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00775, maskMove0), (EN.Certificate.SharedKeys.v03876, maskMove1), (EN.Certificate.SharedKeys.v03979, maskMove2), (EN.Certificate.SharedKeys.v04497, maskMove3), (EN.Certificate.SharedKeys.v04571, maskMove4), (EN.Certificate.SharedKeys.v04994, maskMove5), (EN.Certificate.SharedKeys.v05227, maskMove6), (EN.Certificate.SharedKeys.v06214, maskMove7), (EN.Certificate.SharedKeys.v06466, maskMove8), (EN.Certificate.SharedKeys.v05001, maskMove9), (EN.Certificate.SharedKeys.v05234, maskMove10), (EN.Certificate.SharedKeys.v06221, maskMove11), (EN.Certificate.SharedKeys.v06473, maskMove12), (EN.Certificate.SharedKeys.v07413, maskMove13), (EN.Certificate.SharedKeys.v07503, maskMove14), (EN.Certificate.SharedKeys.v07828, maskMove15), (EN.Certificate.SharedKeys.v08028, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (19529087) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00771, maskMove0), (EN.Certificate.SharedKeys.v03903, maskMove17), (EN.Certificate.SharedKeys.v04079, maskMove18), (EN.Certificate.SharedKeys.v04497, maskMove3), (EN.Certificate.SharedKeys.v04571, maskMove4), (EN.Certificate.SharedKeys.v05416, maskMove19), (EN.Certificate.SharedKeys.v05546, maskMove20), (EN.Certificate.SharedKeys.v06214, maskMove7), (EN.Certificate.SharedKeys.v06466, maskMove8), (EN.Certificate.SharedKeys.v05421, maskMove21), (EN.Certificate.SharedKeys.v05553, maskMove22), (EN.Certificate.SharedKeys.v06221, maskMove11), (EN.Certificate.SharedKeys.v06473, maskMove12), (EN.Certificate.SharedKeys.v07570, maskMove23), (EN.Certificate.SharedKeys.v07654, maskMove24), (EN.Certificate.SharedKeys.v07828, maskMove15), (EN.Certificate.SharedKeys.v08028, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5093227) 33554432, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00768, maskMove0), (EN.Certificate.SharedKeys.v04701, maskMove25), (EN.Certificate.SharedKeys.v04757, maskMove26), (EN.Certificate.SharedKeys.v04994, maskMove5), (EN.Certificate.SharedKeys.v05227, maskMove6), (EN.Certificate.SharedKeys.v05416, maskMove19), (EN.Certificate.SharedKeys.v05546, maskMove20), (EN.Certificate.SharedKeys.v06214, maskMove7), (EN.Certificate.SharedKeys.v06466, maskMove8), (EN.Certificate.SharedKeys.v07017, maskMove27), (EN.Certificate.SharedKeys.v07135, maskMove28), (EN.Certificate.SharedKeys.v07413, maskMove13), (EN.Certificate.SharedKeys.v07503, maskMove14), (EN.Certificate.SharedKeys.v07570, maskMove23), (EN.Certificate.SharedKeys.v07654, maskMove24), (EN.Certificate.SharedKeys.v07828, maskMove15), (EN.Certificate.SharedKeys.v08028, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-7033289) 33554432, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00766, maskMove0), (EN.Certificate.SharedKeys.v04706, maskMove29), (EN.Certificate.SharedKeys.v04764, maskMove30), (EN.Certificate.SharedKeys.v05001, maskMove9), (EN.Certificate.SharedKeys.v05234, maskMove10), (EN.Certificate.SharedKeys.v05421, maskMove21), (EN.Certificate.SharedKeys.v05553, maskMove22), (EN.Certificate.SharedKeys.v06221, maskMove11), (EN.Certificate.SharedKeys.v06473, maskMove12), (EN.Certificate.SharedKeys.v07017, maskMove27), (EN.Certificate.SharedKeys.v07135, maskMove28), (EN.Certificate.SharedKeys.v07413, maskMove13), (EN.Certificate.SharedKeys.v07503, maskMove14), (EN.Certificate.SharedKeys.v07570, maskMove23), (EN.Certificate.SharedKeys.v07654, maskMove24), (EN.Certificate.SharedKeys.v07828, maskMove15), (EN.Certificate.SharedKeys.v08028, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-764217) 16777216, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 3]⟩, -1), (⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00050, maskMove31), (EN.Certificate.SharedKeys.v00196, maskMove32), (EN.Certificate.SharedKeys.v00344, maskMove33), (EN.Certificate.SharedKeys.v00491, maskMove34), (EN.Certificate.SharedKeys.v00612, maskMove35)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (162209) 4194304, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00058, maskMove31), (EN.Certificate.SharedKeys.v00144, maskMove36), (EN.Certificate.SharedKeys.v00330, maskMove37), (EN.Certificate.SharedKeys.v00344, maskMove33), (EN.Certificate.SharedKeys.v00612, maskMove35)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-919501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00053, maskMove31), (EN.Certificate.SharedKeys.v00182, maskMove38), (EN.Certificate.SharedKeys.v00330, maskMove37), (EN.Certificate.SharedKeys.v00491, maskMove34), (EN.Certificate.SharedKeys.v00612, maskMove35)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (4280773) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00196, maskMove39), (EN.Certificate.SharedKeys.v00797, maskMove40), (EN.Certificate.SharedKeys.v01151, maskMove41), (EN.Certificate.SharedKeys.v01855, maskMove42), (EN.Certificate.SharedKeys.v02075, maskMove43), (EN.Certificate.SharedKeys.v01345, maskMove44), (EN.Certificate.SharedKeys.v02122, maskMove45), (EN.Certificate.SharedKeys.v02711, maskMove46), (EN.Certificate.SharedKeys.v03040, maskMove47)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1450695) 16777216, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00206, maskMove39), (EN.Certificate.SharedKeys.v00775, maskMove0), (EN.Certificate.SharedKeys.v01151, maskMove41), (EN.Certificate.SharedKeys.v01315, maskMove48), (EN.Certificate.SharedKeys.v02075, maskMove43), (EN.Certificate.SharedKeys.v01879, maskMove49), (EN.Certificate.SharedKeys.v02122, maskMove45), (EN.Certificate.SharedKeys.v02644, maskMove50), (EN.Certificate.SharedKeys.v03040, maskMove47)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (212177) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00191, maskMove39), (EN.Certificate.SharedKeys.v01046, maskMove51), (EN.Certificate.SharedKeys.v01879, maskMove49), (EN.Certificate.SharedKeys.v01345, maskMove44), (EN.Certificate.SharedKeys.v02122, maskMove45), (EN.Certificate.SharedKeys.v02527, maskMove52), (EN.Certificate.SharedKeys.v02644, maskMove50), (EN.Certificate.SharedKeys.v02711, maskMove46), (EN.Certificate.SharedKeys.v03040, maskMove47)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1973289) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00193, maskMove39), (EN.Certificate.SharedKeys.v01024, maskMove53), (EN.Certificate.SharedKeys.v01315, maskMove48), (EN.Certificate.SharedKeys.v01855, maskMove42), (EN.Certificate.SharedKeys.v02075, maskMove43), (EN.Certificate.SharedKeys.v02527, maskMove52), (EN.Certificate.SharedKeys.v02644, maskMove50), (EN.Certificate.SharedKeys.v02711, maskMove46), (EN.Certificate.SharedKeys.v03040, maskMove47)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (217215132543461529386964231367989553) 6928187166872959493434445777785061376, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00797, maskMove0), (EN.Certificate.SharedKeys.v03806, maskMove54), (EN.Certificate.SharedKeys.v03992, maskMove2), (EN.Certificate.SharedKeys.v04086, maskMove18), (EN.Certificate.SharedKeys.v04584, maskMove4), (EN.Certificate.SharedKeys.v04770, maskMove26), (EN.Certificate.SharedKeys.v05248, maskMove6), (EN.Certificate.SharedKeys.v05574, maskMove20), (EN.Certificate.SharedKeys.v06501, maskMove8), (EN.Certificate.SharedKeys.v04770, maskMove30), (EN.Certificate.SharedKeys.v05248, maskMove10), (EN.Certificate.SharedKeys.v05574, maskMove22), (EN.Certificate.SharedKeys.v06501, maskMove12), (EN.Certificate.SharedKeys.v07149, maskMove28), (EN.Certificate.SharedKeys.v07522, maskMove14), (EN.Certificate.SharedKeys.v07672, maskMove24), (EN.Certificate.SharedKeys.v08035, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5473655) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00793, maskMove0), (EN.Certificate.SharedKeys.v03876, maskMove55), (EN.Certificate.SharedKeys.v03992, maskMove2), (EN.Certificate.SharedKeys.v04503, maskMove3), (EN.Certificate.SharedKeys.v04584, maskMove4), (EN.Certificate.SharedKeys.v05001, maskMove56), (EN.Certificate.SharedKeys.v05248, maskMove6), (EN.Certificate.SharedKeys.v06249, maskMove7), (EN.Certificate.SharedKeys.v06501, maskMove8), (EN.Certificate.SharedKeys.v05001, maskMove57), (EN.Certificate.SharedKeys.v05248, maskMove10), (EN.Certificate.SharedKeys.v06249, maskMove11), (EN.Certificate.SharedKeys.v06501, maskMove12), (EN.Certificate.SharedKeys.v07432, maskMove13), (EN.Certificate.SharedKeys.v07522, maskMove14), (EN.Certificate.SharedKeys.v07835, maskMove15), (EN.Certificate.SharedKeys.v08035, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-42217) 524288, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00790, maskMove0), (EN.Certificate.SharedKeys.v03910, maskMove17), (EN.Certificate.SharedKeys.v04086, maskMove18), (EN.Certificate.SharedKeys.v04503, maskMove3), (EN.Certificate.SharedKeys.v04584, maskMove4), (EN.Certificate.SharedKeys.v05442, maskMove58), (EN.Certificate.SharedKeys.v05574, maskMove20), (EN.Certificate.SharedKeys.v06249, maskMove7), (EN.Certificate.SharedKeys.v06501, maskMove8), (EN.Certificate.SharedKeys.v05442, maskMove21), (EN.Certificate.SharedKeys.v05574, maskMove22), (EN.Certificate.SharedKeys.v06249, maskMove11), (EN.Certificate.SharedKeys.v06501, maskMove12), (EN.Certificate.SharedKeys.v07588, maskMove23), (EN.Certificate.SharedKeys.v07672, maskMove24), (EN.Certificate.SharedKeys.v07835, maskMove15), (EN.Certificate.SharedKeys.v08035, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2283277906425067211576375036840677441) 13856374333745918986868891555570122752, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00787, maskMove59), (EN.Certificate.SharedKeys.v04713, maskMove25), (EN.Certificate.SharedKeys.v04770, maskMove26), (EN.Certificate.SharedKeys.v05001, maskMove56), (EN.Certificate.SharedKeys.v05248, maskMove6), (EN.Certificate.SharedKeys.v05442, maskMove58), (EN.Certificate.SharedKeys.v05574, maskMove20), (EN.Certificate.SharedKeys.v06249, maskMove7), (EN.Certificate.SharedKeys.v06501, maskMove8), (EN.Certificate.SharedKeys.v07031, maskMove27), (EN.Certificate.SharedKeys.v07149, maskMove28), (EN.Certificate.SharedKeys.v07432, maskMove13), (EN.Certificate.SharedKeys.v07522, maskMove14), (EN.Certificate.SharedKeys.v07588, maskMove23), (EN.Certificate.SharedKeys.v07672, maskMove24), (EN.Certificate.SharedKeys.v07835, maskMove15), (EN.Certificate.SharedKeys.v08035, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (11058321) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 3]⟩, ⟨2, 1, 0, 0, #[1, 2]⟩]

theorem keysOK0 : canonicalTargetsOK (1 : ActiveMask 0) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3, 0, 0, #[1, 0, 1]⟩, ⟨3, 3, 0, 0, #[1, 0, 2]⟩, ⟨3, 3, 0, 0, #[1, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 1, 1]⟩, ⟨3, 3, 0, 0, #[2, 0, 0]⟩, ⟨3, 3, 0, 0, #[2, 0, 1]⟩]

theorem keysOK1 : canonicalTargetsOK (3 : ActiveMask 1) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨3, 7, 0, 0, #[0, 2, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (7 : ActiveMask 1) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, ⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, ⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, ⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩]

theorem keysOK3 : canonicalTargetsOK (7 : ActiveMask 2) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (7 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, ⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, ⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, ⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, ⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, ⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (13 : ActiveMask 2) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, ⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (15 : ActiveMask 2) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (30 : ActiveMask 2) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩]

theorem keysOK7 : canonicalTargetsOK (31 : ActiveMask 2) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩]

theorem keysOK8 : canonicalTargetsOK (15 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (29 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (31 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (58 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (58 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (59 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (62 : ActiveMask 3) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (63 : ActiveMask 3) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩]

theorem keysOK15 : canonicalTargetsOK (126 : ActiveMask 3) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩]

theorem keysOK16 : canonicalTargetsOK (127 : ActiveMask 3) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (185 : ActiveMask 3) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (187 : ActiveMask 3) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (220 : ActiveMask 3) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (220 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (221 : ActiveMask 3) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (223 : ActiveMask 3) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK21⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1], #[0, 1]⟩), (7, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (9, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1], #[0, 1]⟩), (2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (9, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-12285) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (14, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (23, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (25, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (29, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3524545) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (20, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (25, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (27, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (29, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1373923) 16777216, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (16, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (23, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (27, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (29, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-507889) 16777216, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(21, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (34, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (41, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (45, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (54, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (53, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (55, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (57, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (59, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (1804185) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(20, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (35, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (41, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (52, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (46, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (55, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (58, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (59, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-229375) 4194304, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (40, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (45, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (52, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (56, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (57, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (58, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (59, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-5920095) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (39, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (53, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (46, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (55, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (56, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (57, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (58, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (59, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2216971) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (13, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (22, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (28, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2741103) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (15, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (22, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (26, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (28, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-6878987) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (17, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (26, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (28, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-537153) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (36, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (37, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (47, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (38, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (48, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (49, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3909287) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (33, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (38, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (43, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (48, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (44, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (49, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (50, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (7053) 262144, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (31, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (36, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (42, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (47, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (43, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (48, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (50, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-232603) 8388608, #[(⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (32, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (37, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (42, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (47, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (44, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (49, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (50, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 3, 0, 1, #[2, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (3 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, ⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩]

theorem keysOK1 : canonicalTargetsOK (7 : ActiveMask 2) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (7 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (13 : ActiveMask 2) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (15 : ActiveMask 2) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (30 : ActiveMask 2) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (31 : ActiveMask 2) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩]

theorem keysOK6 : canonicalTargetsOK (15 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (29 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (31 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (62 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (63 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩]

theorem keysOK11 : canonicalTargetsOK (126 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩]

theorem keysOK12 : canonicalTargetsOK (127 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (61 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (61 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (121 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (121 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (122 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (122 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (123 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (126 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (126 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (633 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (633 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (635 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (635 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (659 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (659 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (663 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (663 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (693 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (693 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (695 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (700 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (700 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (701 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (762 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (763 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (922 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (922 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (923 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (954 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (954 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (955 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (955 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (956 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (956 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (957 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : canonicalTargetsOK (958 : ActiveMask 4) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : canonicalTargetsOK (959 : ActiveMask 4) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK35⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-12484495) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (29, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (35, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (37, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (41, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (46, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (64, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (48, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (54, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (60, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (69, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (77, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1606263702406150710977172544505296733) 12144133315005644969679264602004652032, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (64, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (51, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (54, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (63, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (71, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (57263) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (33, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (37, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (64, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (57, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (60, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (63, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (75, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (77, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (5562193) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (46, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (49, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (64, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (69, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (71, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (77, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1455609) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (45, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (48, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (51, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (54, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (57, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (60, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (63, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (69, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (71, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (77, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-11997061) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (7, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (9, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (6, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (8, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (9, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (6, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (8, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (9, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (42003) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (10, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (21, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (21, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (25, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (22, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (26, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (26, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-890211) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (19, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (22, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (24, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (26, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (24, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (26, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (27, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-341625) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (11, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (21, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (25, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (24, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (26, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (27, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-341625) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (11, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (21, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (25, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (24, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (26, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (27, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-12973007) 67108864, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(20, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (30, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (36, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (38, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (42, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (47, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (47, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (53, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (59, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (70, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (78, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2098546004316589235748108661341) 10141204801825835211973625643008, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (53, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (50, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (53, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (62, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (65, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-4047940452818185201604122440127816165) 13856374333745918986868891555570122752, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (34, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (38, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (56, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (59, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (62, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (65, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (76, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (78, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (397264710733387421005278511969986431) 13856374333745918986868891555570122752, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (44, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (47, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (50, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (53, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (56, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (68, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (70, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (78, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00240
end
