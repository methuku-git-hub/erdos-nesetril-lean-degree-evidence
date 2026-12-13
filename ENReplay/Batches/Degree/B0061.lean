module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (260319) 33554432, #[(⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00208, maskMove0), (EN.Certificate.SharedKeys.v00778, maskMove1), (EN.Certificate.SharedKeys.v01153, maskMove2), (EN.Certificate.SharedKeys.v01322, maskMove3), (EN.Certificate.SharedKeys.v02077, maskMove4), (EN.Certificate.SharedKeys.v01880, maskMove5), (EN.Certificate.SharedKeys.v02123, maskMove6), (EN.Certificate.SharedKeys.v02649, maskMove7), (EN.Certificate.SharedKeys.v03042, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1535331) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00195, maskMove0), (EN.Certificate.SharedKeys.v01031, maskMove9), (EN.Certificate.SharedKeys.v01322, maskMove3), (EN.Certificate.SharedKeys.v01857, maskMove10), (EN.Certificate.SharedKeys.v02077, maskMove4), (EN.Certificate.SharedKeys.v02532, maskMove11), (EN.Certificate.SharedKeys.v02649, maskMove7), (EN.Certificate.SharedKeys.v02712, maskMove12), (EN.Certificate.SharedKeys.v03042, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3311361) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00194, maskMove0), (EN.Certificate.SharedKeys.v01048, maskMove13), (EN.Certificate.SharedKeys.v01880, maskMove5), (EN.Certificate.SharedKeys.v01346, maskMove14), (EN.Certificate.SharedKeys.v02123, maskMove6), (EN.Certificate.SharedKeys.v02532, maskMove11), (EN.Certificate.SharedKeys.v02649, maskMove7), (EN.Certificate.SharedKeys.v02712, maskMove12), (EN.Certificate.SharedKeys.v03042, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2778439) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01027, maskMove15), (EN.Certificate.SharedKeys.v04719, maskMove16), (EN.Certificate.SharedKeys.v05084, maskMove17), (EN.Certificate.SharedKeys.v05182, maskMove18), (EN.Certificate.SharedKeys.v05838, maskMove19), (EN.Certificate.SharedKeys.v07036, maskMove20), (EN.Certificate.SharedKeys.v08244, maskMove21), (EN.Certificate.SharedKeys.v08547, maskMove22), (EN.Certificate.SharedKeys.v08722, maskMove23), (EN.Certificate.SharedKeys.v07056, maskMove24), (EN.Certificate.SharedKeys.v08626, maskMove25), (EN.Certificate.SharedKeys.v08330, maskMove26), (EN.Certificate.SharedKeys.v08897, maskMove27), (EN.Certificate.SharedKeys.v09791, maskMove28), (EN.Certificate.SharedKeys.v09991, maskMove29), (EN.Certificate.SharedKeys.v10040, maskMove30), (EN.Certificate.SharedKeys.v10188, maskMove31)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (69783) 1048576, #[(⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01036, maskMove15), (EN.Certificate.SharedKeys.v03907, maskMove32), (EN.Certificate.SharedKeys.v04226, maskMove33), (EN.Certificate.SharedKeys.v05084, maskMove17), (EN.Certificate.SharedKeys.v05838, maskMove19), (EN.Certificate.SharedKeys.v05424, maskMove34), (EN.Certificate.SharedKeys.v06265, maskMove35), (EN.Certificate.SharedKeys.v08244, maskMove21), (EN.Certificate.SharedKeys.v08722, maskMove23), (EN.Certificate.SharedKeys.v06039, maskMove36), (EN.Certificate.SharedKeys.v06370, maskMove37), (EN.Certificate.SharedKeys.v08626, maskMove25), (EN.Certificate.SharedKeys.v08897, maskMove27), (EN.Certificate.SharedKeys.v09543, maskMove38), (EN.Certificate.SharedKeys.v09716, maskMove39), (EN.Certificate.SharedKeys.v09991, maskMove29), (EN.Certificate.SharedKeys.v10188, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2113833) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01031, maskMove15), (EN.Certificate.SharedKeys.v03958, maskMove40), (EN.Certificate.SharedKeys.v04226, maskMove33), (EN.Certificate.SharedKeys.v05182, maskMove18), (EN.Certificate.SharedKeys.v05838, maskMove19), (EN.Certificate.SharedKeys.v05976, maskMove41), (EN.Certificate.SharedKeys.v06265, maskMove35), (EN.Certificate.SharedKeys.v08547, maskMove22), (EN.Certificate.SharedKeys.v08722, maskMove23), (EN.Certificate.SharedKeys.v05473, maskMove42), (EN.Certificate.SharedKeys.v06370, maskMove37), (EN.Certificate.SharedKeys.v08330, maskMove26), (EN.Certificate.SharedKeys.v08897, maskMove27), (EN.Certificate.SharedKeys.v09609, maskMove43), (EN.Certificate.SharedKeys.v09716, maskMove39), (EN.Certificate.SharedKeys.v10040, maskMove30), (EN.Certificate.SharedKeys.v10188, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5105673) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 692, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01026, maskMove15), (EN.Certificate.SharedKeys.v04946, maskMove44), (EN.Certificate.SharedKeys.v05424, maskMove34), (EN.Certificate.SharedKeys.v05976, maskMove41), (EN.Certificate.SharedKeys.v06265, maskMove35), (EN.Certificate.SharedKeys.v07036, maskMove20), (EN.Certificate.SharedKeys.v08244, maskMove21), (EN.Certificate.SharedKeys.v08547, maskMove22), (EN.Certificate.SharedKeys.v08722, maskMove23), (EN.Certificate.SharedKeys.v09497, maskMove45), (EN.Certificate.SharedKeys.v09543, maskMove38), (EN.Certificate.SharedKeys.v09609, maskMove43), (EN.Certificate.SharedKeys.v09716, maskMove39), (EN.Certificate.SharedKeys.v09791, maskMove28), (EN.Certificate.SharedKeys.v09991, maskMove29), (EN.Certificate.SharedKeys.v10040, maskMove30), (EN.Certificate.SharedKeys.v10188, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1493411) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01025, maskMove15), (EN.Certificate.SharedKeys.v04965, maskMove46), (EN.Certificate.SharedKeys.v06039, maskMove36), (EN.Certificate.SharedKeys.v05473, maskMove42), (EN.Certificate.SharedKeys.v06370, maskMove37), (EN.Certificate.SharedKeys.v07056, maskMove24), (EN.Certificate.SharedKeys.v08626, maskMove25), (EN.Certificate.SharedKeys.v08330, maskMove26), (EN.Certificate.SharedKeys.v08897, maskMove27), (EN.Certificate.SharedKeys.v09497, maskMove45), (EN.Certificate.SharedKeys.v09543, maskMove38), (EN.Certificate.SharedKeys.v09609, maskMove43), (EN.Certificate.SharedKeys.v09716, maskMove39), (EN.Certificate.SharedKeys.v09791, maskMove28), (EN.Certificate.SharedKeys.v09991, maskMove29), (EN.Certificate.SharedKeys.v10040, maskMove30), (EN.Certificate.SharedKeys.v10188, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (4280773) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00196, maskMove0), (EN.Certificate.SharedKeys.v00797, maskMove47), (EN.Certificate.SharedKeys.v01151, maskMove2), (EN.Certificate.SharedKeys.v01855, maskMove48), (EN.Certificate.SharedKeys.v02075, maskMove4), (EN.Certificate.SharedKeys.v01345, maskMove14), (EN.Certificate.SharedKeys.v02122, maskMove6), (EN.Certificate.SharedKeys.v02711, maskMove12), (EN.Certificate.SharedKeys.v03040, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1450695) 16777216, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00206, maskMove0), (EN.Certificate.SharedKeys.v00775, maskMove1), (EN.Certificate.SharedKeys.v01151, maskMove2), (EN.Certificate.SharedKeys.v01315, maskMove3), (EN.Certificate.SharedKeys.v02075, maskMove4), (EN.Certificate.SharedKeys.v01879, maskMove5), (EN.Certificate.SharedKeys.v02122, maskMove6), (EN.Certificate.SharedKeys.v02644, maskMove7), (EN.Certificate.SharedKeys.v03040, maskMove8)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (212177) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00191, maskMove0), (EN.Certificate.SharedKeys.v01046, maskMove13), (EN.Certificate.SharedKeys.v01879, maskMove5), (EN.Certificate.SharedKeys.v01345, maskMove14), (EN.Certificate.SharedKeys.v02122, maskMove6), (EN.Certificate.SharedKeys.v02527, maskMove49), (EN.Certificate.SharedKeys.v02644, maskMove7), (EN.Certificate.SharedKeys.v02711, maskMove12), (EN.Certificate.SharedKeys.v03040, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1973289) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00193, maskMove0), (EN.Certificate.SharedKeys.v01024, maskMove9), (EN.Certificate.SharedKeys.v01315, maskMove3), (EN.Certificate.SharedKeys.v01855, maskMove48), (EN.Certificate.SharedKeys.v02075, maskMove4), (EN.Certificate.SharedKeys.v02527, maskMove49), (EN.Certificate.SharedKeys.v02644, maskMove7), (EN.Certificate.SharedKeys.v02711, maskMove12), (EN.Certificate.SharedKeys.v03040, maskMove8)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2558263) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00798, maskMove1), (EN.Certificate.SharedKeys.v03807, maskMove50), (EN.Certificate.SharedKeys.v03993, maskMove51), (EN.Certificate.SharedKeys.v04087, maskMove52), (EN.Certificate.SharedKeys.v04585, maskMove53), (EN.Certificate.SharedKeys.v04771, maskMove54), (EN.Certificate.SharedKeys.v05249, maskMove55), (EN.Certificate.SharedKeys.v05575, maskMove56), (EN.Certificate.SharedKeys.v06502, maskMove57), (EN.Certificate.SharedKeys.v04773, maskMove58), (EN.Certificate.SharedKeys.v05251, maskMove59), (EN.Certificate.SharedKeys.v05576, maskMove60), (EN.Certificate.SharedKeys.v06503, maskMove61), (EN.Certificate.SharedKeys.v07150, maskMove62), (EN.Certificate.SharedKeys.v07523, maskMove63), (EN.Certificate.SharedKeys.v07673, maskMove64), (EN.Certificate.SharedKeys.v08036, maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-551443) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00794, maskMove1), (EN.Certificate.SharedKeys.v03879, maskMove66), (EN.Certificate.SharedKeys.v03993, maskMove51), (EN.Certificate.SharedKeys.v04504, maskMove67), (EN.Certificate.SharedKeys.v04585, maskMove53), (EN.Certificate.SharedKeys.v05003, maskMove68), (EN.Certificate.SharedKeys.v05249, maskMove55), (EN.Certificate.SharedKeys.v06250, maskMove69), (EN.Certificate.SharedKeys.v06502, maskMove57), (EN.Certificate.SharedKeys.v05005, maskMove70), (EN.Certificate.SharedKeys.v05251, maskMove59), (EN.Certificate.SharedKeys.v06251, maskMove71), (EN.Certificate.SharedKeys.v06503, maskMove61), (EN.Certificate.SharedKeys.v07433, maskMove72), (EN.Certificate.SharedKeys.v07523, maskMove63), (EN.Certificate.SharedKeys.v07836, maskMove73), (EN.Certificate.SharedKeys.v08036, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (4786529) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00788, maskMove1), (EN.Certificate.SharedKeys.v04717, maskMove74), (EN.Certificate.SharedKeys.v04773, maskMove58), (EN.Certificate.SharedKeys.v05005, maskMove70), (EN.Certificate.SharedKeys.v05251, maskMove59), (EN.Certificate.SharedKeys.v05444, maskMove75), (EN.Certificate.SharedKeys.v05576, maskMove60), (EN.Certificate.SharedKeys.v06251, maskMove71), (EN.Certificate.SharedKeys.v06503, maskMove61), (EN.Certificate.SharedKeys.v07032, maskMove76), (EN.Certificate.SharedKeys.v07150, maskMove62), (EN.Certificate.SharedKeys.v07433, maskMove72), (EN.Certificate.SharedKeys.v07523, maskMove63), (EN.Certificate.SharedKeys.v07589, maskMove77), (EN.Certificate.SharedKeys.v07673, maskMove64), (EN.Certificate.SharedKeys.v07836, maskMove73), (EN.Certificate.SharedKeys.v08036, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2544021) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00791, maskMove1), (EN.Certificate.SharedKeys.v03911, maskMove78), (EN.Certificate.SharedKeys.v04087, maskMove52), (EN.Certificate.SharedKeys.v04504, maskMove67), (EN.Certificate.SharedKeys.v04585, maskMove53), (EN.Certificate.SharedKeys.v05443, maskMove79), (EN.Certificate.SharedKeys.v05575, maskMove56), (EN.Certificate.SharedKeys.v06250, maskMove69), (EN.Certificate.SharedKeys.v06502, maskMove57), (EN.Certificate.SharedKeys.v05444, maskMove75), (EN.Certificate.SharedKeys.v05576, maskMove60), (EN.Certificate.SharedKeys.v06251, maskMove71), (EN.Certificate.SharedKeys.v06503, maskMove61), (EN.Certificate.SharedKeys.v07589, maskMove77), (EN.Certificate.SharedKeys.v07673, maskMove64), (EN.Certificate.SharedKeys.v07836, maskMove73), (EN.Certificate.SharedKeys.v08036, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03920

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
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (26333) 524288, #[(⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00789, maskMove0), (EN.Certificate.SharedKeys.v04714, maskMove1), (EN.Certificate.SharedKeys.v04771, maskMove2), (EN.Certificate.SharedKeys.v05003, maskMove3), (EN.Certificate.SharedKeys.v05249, maskMove4), (EN.Certificate.SharedKeys.v05443, maskMove5), (EN.Certificate.SharedKeys.v05575, maskMove6), (EN.Certificate.SharedKeys.v06250, maskMove7), (EN.Certificate.SharedKeys.v06502, maskMove8), (EN.Certificate.SharedKeys.v07032, maskMove9), (EN.Certificate.SharedKeys.v07150, maskMove10), (EN.Certificate.SharedKeys.v07433, maskMove11), (EN.Certificate.SharedKeys.v07523, maskMove12), (EN.Certificate.SharedKeys.v07589, maskMove13), (EN.Certificate.SharedKeys.v07673, maskMove14), (EN.Certificate.SharedKeys.v07836, maskMove15), (EN.Certificate.SharedKeys.v08036, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1646165) 67108864, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04719, maskMove17), (EN.Certificate.SharedKeys.v16179, maskMove18), (EN.Certificate.SharedKeys.v16699, maskMove19), (EN.Certificate.SharedKeys.v16706, maskMove20), (EN.Certificate.SharedKeys.v17947, maskMove21), (EN.Certificate.SharedKeys.v16777, maskMove22), (EN.Certificate.SharedKeys.v18088, maskMove23), (EN.Certificate.SharedKeys.v21646, maskMove24), (EN.Certificate.SharedKeys.v21863, maskMove25), (EN.Certificate.SharedKeys.v16781, maskMove26), (EN.Certificate.SharedKeys.v21654, maskMove27), (EN.Certificate.SharedKeys.v18103, maskMove28), (EN.Certificate.SharedKeys.v21881, maskMove29), (EN.Certificate.SharedKeys.v18288, maskMove30), (EN.Certificate.SharedKeys.v22242, maskMove31), (EN.Certificate.SharedKeys.v22246, maskMove32), (EN.Certificate.SharedKeys.v24250, maskMove33), (EN.Certificate.SharedKeys.v21753, maskMove34), (EN.Certificate.SharedKeys.v21824, maskMove35), (EN.Certificate.SharedKeys.v21844, maskMove36), (EN.Certificate.SharedKeys.v22485, maskMove37), (EN.Certificate.SharedKeys.v24494, maskMove38), (EN.Certificate.SharedKeys.v24660, maskMove39), (EN.Certificate.SharedKeys.v24744, maskMove40), (EN.Certificate.SharedKeys.v24844, maskMove41), (EN.Certificate.SharedKeys.v24499, maskMove42), (EN.Certificate.SharedKeys.v24749, maskMove43), (EN.Certificate.SharedKeys.v24667, maskMove44), (EN.Certificate.SharedKeys.v24849, maskMove45), (EN.Certificate.SharedKeys.v24880, maskMove46), (EN.Certificate.SharedKeys.v24974, maskMove47), (EN.Certificate.SharedKeys.v24979, maskMove48), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-9116121) 67108864, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04718, maskMove17), (EN.Certificate.SharedKeys.v16215, maskMove50), (EN.Certificate.SharedKeys.v16699, maskMove19), (EN.Certificate.SharedKeys.v16861, maskMove51), (EN.Certificate.SharedKeys.v17947, maskMove21), (EN.Certificate.SharedKeys.v17977, maskMove52), (EN.Certificate.SharedKeys.v18088, maskMove23), (EN.Certificate.SharedKeys.v21803, maskMove53), (EN.Certificate.SharedKeys.v21863, maskMove25), (EN.Certificate.SharedKeys.v21630, maskMove54), (EN.Certificate.SharedKeys.v21654, maskMove27), (EN.Certificate.SharedKeys.v21812, maskMove55), (EN.Certificate.SharedKeys.v21881, maskMove29), (EN.Certificate.SharedKeys.v22152, maskMove56), (EN.Certificate.SharedKeys.v22242, maskMove31), (EN.Certificate.SharedKeys.v24219, maskMove57), (EN.Certificate.SharedKeys.v24250, maskMove33), (EN.Certificate.SharedKeys.v18057, maskMove58), (EN.Certificate.SharedKeys.v21824, maskMove35), (EN.Certificate.SharedKeys.v18831, maskMove59), (EN.Certificate.SharedKeys.v22485, maskMove37), (EN.Certificate.SharedKeys.v24633, maskMove60), (EN.Certificate.SharedKeys.v24660, maskMove39), (EN.Certificate.SharedKeys.v24789, maskMove61), (EN.Certificate.SharedKeys.v24844, maskMove41), (EN.Certificate.SharedKeys.v24704, maskMove62), (EN.Certificate.SharedKeys.v24749, maskMove43), (EN.Certificate.SharedKeys.v24794, maskMove63), (EN.Certificate.SharedKeys.v24849, maskMove45), (EN.Certificate.SharedKeys.v24919, maskMove64), (EN.Certificate.SharedKeys.v24974, maskMove47), (EN.Certificate.SharedKeys.v25011, maskMove65), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-7088475) 67108864, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04717, maskMove17), (EN.Certificate.SharedKeys.v16226, maskMove66), (EN.Certificate.SharedKeys.v16706, maskMove20), (EN.Certificate.SharedKeys.v16861, maskMove51), (EN.Certificate.SharedKeys.v17947, maskMove21), (EN.Certificate.SharedKeys.v21624, maskMove67), (EN.Certificate.SharedKeys.v21646, maskMove24), (EN.Certificate.SharedKeys.v21803, maskMove53), (EN.Certificate.SharedKeys.v21863, maskMove25), (EN.Certificate.SharedKeys.v17984, maskMove68), (EN.Certificate.SharedKeys.v18103, maskMove28), (EN.Certificate.SharedKeys.v21812, maskMove55), (EN.Certificate.SharedKeys.v21881, maskMove29), (EN.Certificate.SharedKeys.v22156, maskMove69), (EN.Certificate.SharedKeys.v22246, maskMove32), (EN.Certificate.SharedKeys.v24219, maskMove57), (EN.Certificate.SharedKeys.v24250, maskMove33), (EN.Certificate.SharedKeys.v18074, maskMove70), (EN.Certificate.SharedKeys.v21844, maskMove36), (EN.Certificate.SharedKeys.v18831, maskMove59), (EN.Certificate.SharedKeys.v22485, maskMove37), (EN.Certificate.SharedKeys.v24699, maskMove71), (EN.Certificate.SharedKeys.v24744, maskMove40), (EN.Certificate.SharedKeys.v24789, maskMove61), (EN.Certificate.SharedKeys.v24844, maskMove41), (EN.Certificate.SharedKeys.v24640, maskMove72), (EN.Certificate.SharedKeys.v24667, maskMove44), (EN.Certificate.SharedKeys.v24794, maskMove63), (EN.Certificate.SharedKeys.v24849, maskMove45), (EN.Certificate.SharedKeys.v24924, maskMove73), (EN.Certificate.SharedKeys.v24979, maskMove48), (EN.Certificate.SharedKeys.v25011, maskMove65), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (222105) 8388608, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04716, maskMove17), (EN.Certificate.SharedKeys.v16678, maskMove74), (EN.Certificate.SharedKeys.v16777, maskMove22), (EN.Certificate.SharedKeys.v17977, maskMove52), (EN.Certificate.SharedKeys.v18088, maskMove23), (EN.Certificate.SharedKeys.v21624, maskMove67), (EN.Certificate.SharedKeys.v21646, maskMove24), (EN.Certificate.SharedKeys.v21803, maskMove53), (EN.Certificate.SharedKeys.v21863, maskMove25), (EN.Certificate.SharedKeys.v18206, maskMove75), (EN.Certificate.SharedKeys.v18288, maskMove30), (EN.Certificate.SharedKeys.v22152, maskMove56), (EN.Certificate.SharedKeys.v22242, maskMove31), (EN.Certificate.SharedKeys.v22156, maskMove69), (EN.Certificate.SharedKeys.v22246, maskMove32), (EN.Certificate.SharedKeys.v24219, maskMove57), (EN.Certificate.SharedKeys.v24250, maskMove33), (EN.Certificate.SharedKeys.v24466, maskMove76), (EN.Certificate.SharedKeys.v24494, maskMove38), (EN.Certificate.SharedKeys.v24633, maskMove60), (EN.Certificate.SharedKeys.v24660, maskMove39), (EN.Certificate.SharedKeys.v24699, maskMove71), (EN.Certificate.SharedKeys.v24744, maskMove40), (EN.Certificate.SharedKeys.v24789, maskMove61), (EN.Certificate.SharedKeys.v24844, maskMove41), (EN.Certificate.SharedKeys.v24863, maskMove77), (EN.Certificate.SharedKeys.v24880, maskMove46), (EN.Certificate.SharedKeys.v24919, maskMove64), (EN.Certificate.SharedKeys.v24974, maskMove47), (EN.Certificate.SharedKeys.v24924, maskMove73), (EN.Certificate.SharedKeys.v24979, maskMove48), (EN.Certificate.SharedKeys.v25011, maskMove65), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (3595589) 33554432, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04715, maskMove17), (EN.Certificate.SharedKeys.v16681, maskMove78), (EN.Certificate.SharedKeys.v16781, maskMove26), (EN.Certificate.SharedKeys.v21630, maskMove54), (EN.Certificate.SharedKeys.v21654, maskMove27), (EN.Certificate.SharedKeys.v17984, maskMove68), (EN.Certificate.SharedKeys.v18103, maskMove28), (EN.Certificate.SharedKeys.v21812, maskMove55), (EN.Certificate.SharedKeys.v21881, maskMove29), (EN.Certificate.SharedKeys.v18206, maskMove75), (EN.Certificate.SharedKeys.v18288, maskMove30), (EN.Certificate.SharedKeys.v22152, maskMove56), (EN.Certificate.SharedKeys.v22242, maskMove31), (EN.Certificate.SharedKeys.v22156, maskMove69), (EN.Certificate.SharedKeys.v22246, maskMove32), (EN.Certificate.SharedKeys.v24219, maskMove57), (EN.Certificate.SharedKeys.v24250, maskMove33), (EN.Certificate.SharedKeys.v24471, maskMove79), (EN.Certificate.SharedKeys.v24499, maskMove42), (EN.Certificate.SharedKeys.v24704, maskMove62), (EN.Certificate.SharedKeys.v24749, maskMove43), (EN.Certificate.SharedKeys.v24640, maskMove72), (EN.Certificate.SharedKeys.v24667, maskMove44), (EN.Certificate.SharedKeys.v24794, maskMove63), (EN.Certificate.SharedKeys.v24849, maskMove45), (EN.Certificate.SharedKeys.v24863, maskMove77), (EN.Certificate.SharedKeys.v24880, maskMove46), (EN.Certificate.SharedKeys.v24919, maskMove64), (EN.Certificate.SharedKeys.v24974, maskMove47), (EN.Certificate.SharedKeys.v24924, maskMove73), (EN.Certificate.SharedKeys.v24979, maskMove48), (EN.Certificate.SharedKeys.v25011, maskMove65), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (3933543) 67108864, #[(⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04714, maskMove17), (EN.Certificate.SharedKeys.v17919, maskMove80), (EN.Certificate.SharedKeys.v21753, maskMove34), (EN.Certificate.SharedKeys.v18057, maskMove58), (EN.Certificate.SharedKeys.v21824, maskMove35), (EN.Certificate.SharedKeys.v18074, maskMove70), (EN.Certificate.SharedKeys.v21844, maskMove36), (EN.Certificate.SharedKeys.v18831, maskMove59), (EN.Certificate.SharedKeys.v22485, maskMove37), (EN.Certificate.SharedKeys.v24466, maskMove76), (EN.Certificate.SharedKeys.v24494, maskMove38), (EN.Certificate.SharedKeys.v24633, maskMove60), (EN.Certificate.SharedKeys.v24660, maskMove39), (EN.Certificate.SharedKeys.v24699, maskMove71), (EN.Certificate.SharedKeys.v24744, maskMove40), (EN.Certificate.SharedKeys.v24789, maskMove61), (EN.Certificate.SharedKeys.v24844, maskMove41), (EN.Certificate.SharedKeys.v24471, maskMove79), (EN.Certificate.SharedKeys.v24499, maskMove42), (EN.Certificate.SharedKeys.v24704, maskMove62), (EN.Certificate.SharedKeys.v24749, maskMove43), (EN.Certificate.SharedKeys.v24640, maskMove72), (EN.Certificate.SharedKeys.v24667, maskMove44), (EN.Certificate.SharedKeys.v24794, maskMove63), (EN.Certificate.SharedKeys.v24849, maskMove45), (EN.Certificate.SharedKeys.v24863, maskMove77), (EN.Certificate.SharedKeys.v24880, maskMove46), (EN.Certificate.SharedKeys.v24919, maskMove64), (EN.Certificate.SharedKeys.v24974, maskMove47), (EN.Certificate.SharedKeys.v24924, maskMove73), (EN.Certificate.SharedKeys.v24979, maskMove48), (EN.Certificate.SharedKeys.v25011, maskMove65), (EN.Certificate.SharedKeys.v25049, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1807633) 16777216, #[(⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00264, maskMove81), (EN.Certificate.SharedKeys.v00856, maskMove82), (EN.Certificate.SharedKeys.v01268, maskMove83), (EN.Certificate.SharedKeys.v01930, maskMove84), (EN.Certificate.SharedKeys.v02193, maskMove85), (EN.Certificate.SharedKeys.v01404, maskMove86), (EN.Certificate.SharedKeys.v02197, maskMove87), (EN.Certificate.SharedKeys.v02767, maskMove88), (EN.Certificate.SharedKeys.v03082, maskMove89)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (580161) 8388608, #[(⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 58, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00261, maskMove81), (EN.Certificate.SharedKeys.v01070, maskMove90), (EN.Certificate.SharedKeys.v01401, maskMove91), (EN.Certificate.SharedKeys.v01930, maskMove84), (EN.Certificate.SharedKeys.v02193, maskMove85), (EN.Certificate.SharedKeys.v02549, maskMove92), (EN.Certificate.SharedKeys.v02759, maskMove93), (EN.Certificate.SharedKeys.v02767, maskMove88), (EN.Certificate.SharedKeys.v03082, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (7039381) 67108864, #[(⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00267, maskMove94), (EN.Certificate.SharedKeys.v00852, maskMove0), (EN.Certificate.SharedKeys.v01268, maskMove83), (EN.Certificate.SharedKeys.v01401, maskMove91), (EN.Certificate.SharedKeys.v02193, maskMove85), (EN.Certificate.SharedKeys.v01933, maskMove95), (EN.Certificate.SharedKeys.v02197, maskMove87), (EN.Certificate.SharedKeys.v02759, maskMove93), (EN.Certificate.SharedKeys.v03082, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1012155) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00260, maskMove81), (EN.Certificate.SharedKeys.v01064, maskMove96), (EN.Certificate.SharedKeys.v01933, maskMove95), (EN.Certificate.SharedKeys.v01404, maskMove86), (EN.Certificate.SharedKeys.v02197, maskMove87), (EN.Certificate.SharedKeys.v02549, maskMove92), (EN.Certificate.SharedKeys.v02759, maskMove93), (EN.Certificate.SharedKeys.v02767, maskMove88), (EN.Certificate.SharedKeys.v03082, maskMove89)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8685843) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01061, maskMove97), (EN.Certificate.SharedKeys.v04726, maskMove98), (EN.Certificate.SharedKeys.v05098, maskMove99), (EN.Certificate.SharedKeys.v05154, maskMove100), (EN.Certificate.SharedKeys.v05854, maskMove101), (EN.Certificate.SharedKeys.v07030, maskMove102), (EN.Certificate.SharedKeys.v08272, maskMove103), (EN.Certificate.SharedKeys.v08566, maskMove104), (EN.Certificate.SharedKeys.v08757, maskMove105), (EN.Certificate.SharedKeys.v07070, maskMove106), (EN.Certificate.SharedKeys.v08585, maskMove107), (EN.Certificate.SharedKeys.v08289, maskMove108), (EN.Certificate.SharedKeys.v08792, maskMove109), (EN.Certificate.SharedKeys.v09780, maskMove110), (EN.Certificate.SharedKeys.v10005, maskMove111), (EN.Certificate.SharedKeys.v10019, maskMove112), (EN.Certificate.SharedKeys.v10200, maskMove113)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-310347) 8388608, #[(⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01070, maskMove97), (EN.Certificate.SharedKeys.v03919, maskMove114), (EN.Certificate.SharedKeys.v04242, maskMove115), (EN.Certificate.SharedKeys.v05098, maskMove99), (EN.Certificate.SharedKeys.v05854, maskMove101), (EN.Certificate.SharedKeys.v05431, maskMove116), (EN.Certificate.SharedKeys.v06279, maskMove117), (EN.Certificate.SharedKeys.v08272, maskMove103), (EN.Certificate.SharedKeys.v08757, maskMove105), (EN.Certificate.SharedKeys.v06014, maskMove118), (EN.Certificate.SharedKeys.v06321, maskMove119), (EN.Certificate.SharedKeys.v08585, maskMove107), (EN.Certificate.SharedKeys.v08792, maskMove109), (EN.Certificate.SharedKeys.v09562, maskMove120), (EN.Certificate.SharedKeys.v09728, maskMove121), (EN.Certificate.SharedKeys.v10005, maskMove111), (EN.Certificate.SharedKeys.v10200, maskMove113)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2127905) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01065, maskMove97), (EN.Certificate.SharedKeys.v03939, maskMove122), (EN.Certificate.SharedKeys.v04242, maskMove115), (EN.Certificate.SharedKeys.v05154, maskMove100), (EN.Certificate.SharedKeys.v05854, maskMove101), (EN.Certificate.SharedKeys.v05982, maskMove123), (EN.Certificate.SharedKeys.v06279, maskMove117), (EN.Certificate.SharedKeys.v08566, maskMove104), (EN.Certificate.SharedKeys.v08757, maskMove105), (EN.Certificate.SharedKeys.v05461, maskMove124), (EN.Certificate.SharedKeys.v06321, maskMove119), (EN.Certificate.SharedKeys.v08289, maskMove108), (EN.Certificate.SharedKeys.v08792, maskMove109), (EN.Certificate.SharedKeys.v09595, maskMove125), (EN.Certificate.SharedKeys.v09728, maskMove121), (EN.Certificate.SharedKeys.v10019, maskMove112), (EN.Certificate.SharedKeys.v10200, maskMove113)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5645811) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01060, maskMove97), (EN.Certificate.SharedKeys.v04952, maskMove126), (EN.Certificate.SharedKeys.v05431, maskMove116), (EN.Certificate.SharedKeys.v05982, maskMove123), (EN.Certificate.SharedKeys.v06279, maskMove117), (EN.Certificate.SharedKeys.v07030, maskMove102), (EN.Certificate.SharedKeys.v08272, maskMove103), (EN.Certificate.SharedKeys.v08566, maskMove104), (EN.Certificate.SharedKeys.v08757, maskMove105), (EN.Certificate.SharedKeys.v09505, maskMove127), (EN.Certificate.SharedKeys.v09562, maskMove120), (EN.Certificate.SharedKeys.v09595, maskMove125), (EN.Certificate.SharedKeys.v09728, maskMove121), (EN.Certificate.SharedKeys.v09780, maskMove110), (EN.Certificate.SharedKeys.v10005, maskMove111), (EN.Certificate.SharedKeys.v10019, maskMove112), (EN.Certificate.SharedKeys.v10200, maskMove113)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-6319507) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01059, maskMove97), (EN.Certificate.SharedKeys.v04982, maskMove128), (EN.Certificate.SharedKeys.v06014, maskMove118), (EN.Certificate.SharedKeys.v05461, maskMove124), (EN.Certificate.SharedKeys.v06321, maskMove119), (EN.Certificate.SharedKeys.v07070, maskMove106), (EN.Certificate.SharedKeys.v08585, maskMove107), (EN.Certificate.SharedKeys.v08289, maskMove108), (EN.Certificate.SharedKeys.v08792, maskMove109), (EN.Certificate.SharedKeys.v09505, maskMove127), (EN.Certificate.SharedKeys.v09562, maskMove120), (EN.Certificate.SharedKeys.v09595, maskMove125), (EN.Certificate.SharedKeys.v09728, maskMove121), (EN.Certificate.SharedKeys.v09780, maskMove110), (EN.Certificate.SharedKeys.v10005, maskMove111), (EN.Certificate.SharedKeys.v10019, maskMove112), (EN.Certificate.SharedKeys.v10200, maskMove113)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03936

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
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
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
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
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
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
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
  source := 24637
  destination := 923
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
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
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
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5910291) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00856, maskMove0), (EN.Certificate.SharedKeys.v03825, maskMove1), (EN.Certificate.SharedKeys.v04045, maskMove2), (EN.Certificate.SharedKeys.v04111, maskMove3), (EN.Certificate.SharedKeys.v04615, maskMove4), (EN.Certificate.SharedKeys.v04806, maskMove5), (EN.Certificate.SharedKeys.v05328, maskMove6), (EN.Certificate.SharedKeys.v05611, maskMove7), (EN.Certificate.SharedKeys.v06545, maskMove8), (EN.Certificate.SharedKeys.v04823, maskMove9), (EN.Certificate.SharedKeys.v05354, maskMove10), (EN.Certificate.SharedKeys.v05638, maskMove11), (EN.Certificate.SharedKeys.v06579, maskMove12), (EN.Certificate.SharedKeys.v07184, maskMove13), (EN.Certificate.SharedKeys.v07554, maskMove14), (EN.Certificate.SharedKeys.v07702, maskMove15), (EN.Certificate.SharedKeys.v08056, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2938405) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00844, maskMove0), (EN.Certificate.SharedKeys.v04725, maskMove17), (EN.Certificate.SharedKeys.v04806, maskMove5), (EN.Certificate.SharedKeys.v05033, maskMove18), (EN.Certificate.SharedKeys.v05328, maskMove6), (EN.Certificate.SharedKeys.v05438, maskMove19), (EN.Certificate.SharedKeys.v05611, maskMove7), (EN.Certificate.SharedKeys.v06293, maskMove20), (EN.Certificate.SharedKeys.v06545, maskMove8), (EN.Certificate.SharedKeys.v07066, maskMove21), (EN.Certificate.SharedKeys.v07184, maskMove13), (EN.Certificate.SharedKeys.v07464, maskMove22), (EN.Certificate.SharedKeys.v07554, maskMove14), (EN.Certificate.SharedKeys.v07618, maskMove23), (EN.Certificate.SharedKeys.v07702, maskMove15), (EN.Certificate.SharedKeys.v07856, maskMove24), (EN.Certificate.SharedKeys.v08056, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (901561) 33554432, #[(⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00851, maskMove0), (EN.Certificate.SharedKeys.v03895, maskMove25), (EN.Certificate.SharedKeys.v04045, maskMove2), (EN.Certificate.SharedKeys.v04527, maskMove26), (EN.Certificate.SharedKeys.v04615, maskMove4), (EN.Certificate.SharedKeys.v05033, maskMove18), (EN.Certificate.SharedKeys.v05328, maskMove6), (EN.Certificate.SharedKeys.v06293, maskMove20), (EN.Certificate.SharedKeys.v06545, maskMove8), (EN.Certificate.SharedKeys.v05052, maskMove27), (EN.Certificate.SharedKeys.v05354, maskMove10), (EN.Certificate.SharedKeys.v06327, maskMove28), (EN.Certificate.SharedKeys.v06579, maskMove12), (EN.Certificate.SharedKeys.v07464, maskMove22), (EN.Certificate.SharedKeys.v07554, maskMove14), (EN.Certificate.SharedKeys.v07856, maskMove24), (EN.Certificate.SharedKeys.v08056, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4362233) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00847, maskMove0), (EN.Certificate.SharedKeys.v03937, maskMove29), (EN.Certificate.SharedKeys.v04111, maskMove3), (EN.Certificate.SharedKeys.v04527, maskMove26), (EN.Certificate.SharedKeys.v04615, maskMove4), (EN.Certificate.SharedKeys.v05438, maskMove19), (EN.Certificate.SharedKeys.v05611, maskMove7), (EN.Certificate.SharedKeys.v06293, maskMove20), (EN.Certificate.SharedKeys.v06545, maskMove8), (EN.Certificate.SharedKeys.v05460, maskMove30), (EN.Certificate.SharedKeys.v05638, maskMove11), (EN.Certificate.SharedKeys.v06327, maskMove28), (EN.Certificate.SharedKeys.v06579, maskMove12), (EN.Certificate.SharedKeys.v07618, maskMove23), (EN.Certificate.SharedKeys.v07702, maskMove15), (EN.Certificate.SharedKeys.v07856, maskMove24), (EN.Certificate.SharedKeys.v08056, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-17125371) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00843, maskMove0), (EN.Certificate.SharedKeys.v04733, maskMove31), (EN.Certificate.SharedKeys.v04823, maskMove9), (EN.Certificate.SharedKeys.v05052, maskMove27), (EN.Certificate.SharedKeys.v05354, maskMove10), (EN.Certificate.SharedKeys.v05460, maskMove30), (EN.Certificate.SharedKeys.v05638, maskMove11), (EN.Certificate.SharedKeys.v06327, maskMove28), (EN.Certificate.SharedKeys.v06579, maskMove12), (EN.Certificate.SharedKeys.v07066, maskMove21), (EN.Certificate.SharedKeys.v07184, maskMove13), (EN.Certificate.SharedKeys.v07464, maskMove22), (EN.Certificate.SharedKeys.v07554, maskMove14), (EN.Certificate.SharedKeys.v07618, maskMove23), (EN.Certificate.SharedKeys.v07702, maskMove15), (EN.Certificate.SharedKeys.v07856, maskMove24), (EN.Certificate.SharedKeys.v08056, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1117997) 8388608, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04726, maskMove32), (EN.Certificate.SharedKeys.v16180, maskMove33), (EN.Certificate.SharedKeys.v16700, maskMove34), (EN.Certificate.SharedKeys.v16705, maskMove35), (EN.Certificate.SharedKeys.v17949, maskMove36), (EN.Certificate.SharedKeys.v16776, maskMove37), (EN.Certificate.SharedKeys.v18090, maskMove38), (EN.Certificate.SharedKeys.v21648, maskMove39), (EN.Certificate.SharedKeys.v21866, maskMove40), (EN.Certificate.SharedKeys.v16783, maskMove41), (EN.Certificate.SharedKeys.v21652, maskMove42), (EN.Certificate.SharedKeys.v18101, maskMove43), (EN.Certificate.SharedKeys.v21878, maskMove44), (EN.Certificate.SharedKeys.v18286, maskMove45), (EN.Certificate.SharedKeys.v22239, maskMove46), (EN.Certificate.SharedKeys.v22249, maskMove47), (EN.Certificate.SharedKeys.v24251, maskMove48), (EN.Certificate.SharedKeys.v21755, maskMove49), (EN.Certificate.SharedKeys.v21826, maskMove50), (EN.Certificate.SharedKeys.v21838, maskMove51), (EN.Certificate.SharedKeys.v22488, maskMove52), (EN.Certificate.SharedKeys.v24493, maskMove53), (EN.Certificate.SharedKeys.v24661, maskMove54), (EN.Certificate.SharedKeys.v24745, maskMove55), (EN.Certificate.SharedKeys.v24845, maskMove56), (EN.Certificate.SharedKeys.v24500, maskMove57), (EN.Certificate.SharedKeys.v24748, maskMove58), (EN.Certificate.SharedKeys.v24666, maskMove59), (EN.Certificate.SharedKeys.v24848, maskMove60), (EN.Certificate.SharedKeys.v24879, maskMove61), (EN.Certificate.SharedKeys.v24975, maskMove62), (EN.Certificate.SharedKeys.v24978, maskMove63), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1966401) 33554432, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04725, maskMove32), (EN.Certificate.SharedKeys.v16218, maskMove65), (EN.Certificate.SharedKeys.v16700, maskMove34), (EN.Certificate.SharedKeys.v16864, maskMove66), (EN.Certificate.SharedKeys.v17949, maskMove36), (EN.Certificate.SharedKeys.v17978, maskMove67), (EN.Certificate.SharedKeys.v18090, maskMove38), (EN.Certificate.SharedKeys.v21805, maskMove68), (EN.Certificate.SharedKeys.v21866, maskMove40), (EN.Certificate.SharedKeys.v21629, maskMove69), (EN.Certificate.SharedKeys.v21652, maskMove42), (EN.Certificate.SharedKeys.v21809, maskMove70), (EN.Certificate.SharedKeys.v21878, maskMove44), (EN.Certificate.SharedKeys.v22149, maskMove71), (EN.Certificate.SharedKeys.v22239, maskMove46), (EN.Certificate.SharedKeys.v24220, maskMove72), (EN.Certificate.SharedKeys.v24251, maskMove48), (EN.Certificate.SharedKeys.v18059, maskMove73), (EN.Certificate.SharedKeys.v21826, maskMove50), (EN.Certificate.SharedKeys.v18834, maskMove74), (EN.Certificate.SharedKeys.v22488, maskMove52), (EN.Certificate.SharedKeys.v24634, maskMove75), (EN.Certificate.SharedKeys.v24661, maskMove54), (EN.Certificate.SharedKeys.v24790, maskMove76), (EN.Certificate.SharedKeys.v24845, maskMove56), (EN.Certificate.SharedKeys.v24703, maskMove77), (EN.Certificate.SharedKeys.v24748, maskMove58), (EN.Certificate.SharedKeys.v24793, maskMove78), (EN.Certificate.SharedKeys.v24848, maskMove60), (EN.Certificate.SharedKeys.v24920, maskMove79), (EN.Certificate.SharedKeys.v24975, maskMove62), (EN.Certificate.SharedKeys.v25012, maskMove80), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2301647) 67108864, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04724, maskMove32), (EN.Certificate.SharedKeys.v16221, maskMove81), (EN.Certificate.SharedKeys.v16705, maskMove35), (EN.Certificate.SharedKeys.v16864, maskMove66), (EN.Certificate.SharedKeys.v17949, maskMove36), (EN.Certificate.SharedKeys.v21625, maskMove82), (EN.Certificate.SharedKeys.v21648, maskMove39), (EN.Certificate.SharedKeys.v21805, maskMove68), (EN.Certificate.SharedKeys.v21866, maskMove40), (EN.Certificate.SharedKeys.v17982, maskMove83), (EN.Certificate.SharedKeys.v18101, maskMove43), (EN.Certificate.SharedKeys.v21809, maskMove70), (EN.Certificate.SharedKeys.v21878, maskMove44), (EN.Certificate.SharedKeys.v22159, maskMove84), (EN.Certificate.SharedKeys.v22249, maskMove47), (EN.Certificate.SharedKeys.v24220, maskMove72), (EN.Certificate.SharedKeys.v24251, maskMove48), (EN.Certificate.SharedKeys.v18069, maskMove85), (EN.Certificate.SharedKeys.v21838, maskMove51), (EN.Certificate.SharedKeys.v18834, maskMove74), (EN.Certificate.SharedKeys.v22488, maskMove52), (EN.Certificate.SharedKeys.v24700, maskMove86), (EN.Certificate.SharedKeys.v24745, maskMove55), (EN.Certificate.SharedKeys.v24790, maskMove76), (EN.Certificate.SharedKeys.v24845, maskMove56), (EN.Certificate.SharedKeys.v24639, maskMove87), (EN.Certificate.SharedKeys.v24666, maskMove59), (EN.Certificate.SharedKeys.v24793, maskMove78), (EN.Certificate.SharedKeys.v24848, maskMove60), (EN.Certificate.SharedKeys.v24923, maskMove88), (EN.Certificate.SharedKeys.v24978, maskMove63), (EN.Certificate.SharedKeys.v25012, maskMove80), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-74487) 8388608, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04723, maskMove32), (EN.Certificate.SharedKeys.v16676, maskMove89), (EN.Certificate.SharedKeys.v16776, maskMove37), (EN.Certificate.SharedKeys.v17978, maskMove67), (EN.Certificate.SharedKeys.v18090, maskMove38), (EN.Certificate.SharedKeys.v21625, maskMove82), (EN.Certificate.SharedKeys.v21648, maskMove39), (EN.Certificate.SharedKeys.v21805, maskMove68), (EN.Certificate.SharedKeys.v21866, maskMove40), (EN.Certificate.SharedKeys.v18204, maskMove90), (EN.Certificate.SharedKeys.v18286, maskMove45), (EN.Certificate.SharedKeys.v22149, maskMove71), (EN.Certificate.SharedKeys.v22239, maskMove46), (EN.Certificate.SharedKeys.v22159, maskMove84), (EN.Certificate.SharedKeys.v22249, maskMove47), (EN.Certificate.SharedKeys.v24220, maskMove72), (EN.Certificate.SharedKeys.v24251, maskMove48), (EN.Certificate.SharedKeys.v24465, maskMove91), (EN.Certificate.SharedKeys.v24493, maskMove53), (EN.Certificate.SharedKeys.v24634, maskMove75), (EN.Certificate.SharedKeys.v24661, maskMove54), (EN.Certificate.SharedKeys.v24700, maskMove86), (EN.Certificate.SharedKeys.v24745, maskMove55), (EN.Certificate.SharedKeys.v24790, maskMove76), (EN.Certificate.SharedKeys.v24845, maskMove56), (EN.Certificate.SharedKeys.v24862, maskMove92), (EN.Certificate.SharedKeys.v24879, maskMove61), (EN.Certificate.SharedKeys.v24920, maskMove79), (EN.Certificate.SharedKeys.v24975, maskMove62), (EN.Certificate.SharedKeys.v24923, maskMove88), (EN.Certificate.SharedKeys.v24978, maskMove63), (EN.Certificate.SharedKeys.v25012, maskMove80), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1843045) 33554432, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04722, maskMove32), (EN.Certificate.SharedKeys.v16683, maskMove93), (EN.Certificate.SharedKeys.v16783, maskMove41), (EN.Certificate.SharedKeys.v21629, maskMove69), (EN.Certificate.SharedKeys.v21652, maskMove42), (EN.Certificate.SharedKeys.v17982, maskMove83), (EN.Certificate.SharedKeys.v18101, maskMove43), (EN.Certificate.SharedKeys.v21809, maskMove70), (EN.Certificate.SharedKeys.v21878, maskMove44), (EN.Certificate.SharedKeys.v18204, maskMove90), (EN.Certificate.SharedKeys.v18286, maskMove45), (EN.Certificate.SharedKeys.v22149, maskMove71), (EN.Certificate.SharedKeys.v22239, maskMove46), (EN.Certificate.SharedKeys.v22159, maskMove84), (EN.Certificate.SharedKeys.v22249, maskMove47), (EN.Certificate.SharedKeys.v24220, maskMove72), (EN.Certificate.SharedKeys.v24251, maskMove48), (EN.Certificate.SharedKeys.v24472, maskMove94), (EN.Certificate.SharedKeys.v24500, maskMove57), (EN.Certificate.SharedKeys.v24703, maskMove77), (EN.Certificate.SharedKeys.v24748, maskMove58), (EN.Certificate.SharedKeys.v24639, maskMove87), (EN.Certificate.SharedKeys.v24666, maskMove59), (EN.Certificate.SharedKeys.v24793, maskMove78), (EN.Certificate.SharedKeys.v24848, maskMove60), (EN.Certificate.SharedKeys.v24862, maskMove92), (EN.Certificate.SharedKeys.v24879, maskMove61), (EN.Certificate.SharedKeys.v24920, maskMove79), (EN.Certificate.SharedKeys.v24975, maskMove62), (EN.Certificate.SharedKeys.v24923, maskMove88), (EN.Certificate.SharedKeys.v24978, maskMove63), (EN.Certificate.SharedKeys.v25012, maskMove80), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1315983) 16777216, #[(⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04721, maskMove32), (EN.Certificate.SharedKeys.v17921, maskMove95), (EN.Certificate.SharedKeys.v21755, maskMove49), (EN.Certificate.SharedKeys.v18059, maskMove73), (EN.Certificate.SharedKeys.v21826, maskMove50), (EN.Certificate.SharedKeys.v18069, maskMove85), (EN.Certificate.SharedKeys.v21838, maskMove51), (EN.Certificate.SharedKeys.v18834, maskMove74), (EN.Certificate.SharedKeys.v22488, maskMove52), (EN.Certificate.SharedKeys.v24465, maskMove91), (EN.Certificate.SharedKeys.v24493, maskMove53), (EN.Certificate.SharedKeys.v24634, maskMove75), (EN.Certificate.SharedKeys.v24661, maskMove54), (EN.Certificate.SharedKeys.v24700, maskMove86), (EN.Certificate.SharedKeys.v24745, maskMove55), (EN.Certificate.SharedKeys.v24790, maskMove76), (EN.Certificate.SharedKeys.v24845, maskMove56), (EN.Certificate.SharedKeys.v24472, maskMove94), (EN.Certificate.SharedKeys.v24500, maskMove57), (EN.Certificate.SharedKeys.v24703, maskMove77), (EN.Certificate.SharedKeys.v24748, maskMove58), (EN.Certificate.SharedKeys.v24639, maskMove87), (EN.Certificate.SharedKeys.v24666, maskMove59), (EN.Certificate.SharedKeys.v24793, maskMove78), (EN.Certificate.SharedKeys.v24848, maskMove60), (EN.Certificate.SharedKeys.v24862, maskMove92), (EN.Certificate.SharedKeys.v24879, maskMove61), (EN.Certificate.SharedKeys.v24920, maskMove79), (EN.Certificate.SharedKeys.v24975, maskMove62), (EN.Certificate.SharedKeys.v24923, maskMove88), (EN.Certificate.SharedKeys.v24978, maskMove63), (EN.Certificate.SharedKeys.v25012, maskMove80), (EN.Certificate.SharedKeys.v25050, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00003, maskMove96), (EN.Certificate.SharedKeys.v00037, maskMove97), (EN.Certificate.SharedKeys.v00078, maskMove98)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, maskMove96), (EN.Certificate.SharedKeys.v00021, maskMove99), (EN.Certificate.SharedKeys.v00078, maskMove98)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-12285) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00038, maskMove99), (EN.Certificate.SharedKeys.v00127, maskMove100), (EN.Certificate.SharedKeys.v00290, maskMove101), (EN.Certificate.SharedKeys.v00414, maskMove102), (EN.Certificate.SharedKeys.v00596, maskMove103)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3524545) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00029, maskMove99), (EN.Certificate.SharedKeys.v00241, maskMove104), (EN.Certificate.SharedKeys.v00414, maskMove102), (EN.Certificate.SharedKeys.v00482, maskMove105), (EN.Certificate.SharedKeys.v00596, maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1373923) 16777216, #[(⟨3, 3, 0, 0, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, maskMove99), (EN.Certificate.SharedKeys.v00170, maskMove106), (EN.Certificate.SharedKeys.v00290, maskMove101), (EN.Certificate.SharedKeys.v00482, maskMove105), (EN.Certificate.SharedKeys.v00596, maskMove103)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2114313) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 1, 1]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 127, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00129, maskMove0), (EN.Certificate.SharedKeys.v00729, maskMove1), (EN.Certificate.SharedKeys.v00879, maskMove2), (EN.Certificate.SharedKeys.v00948, maskMove3), (EN.Certificate.SharedKeys.v01524, maskMove4), (EN.Certificate.SharedKeys.v00948, maskMove5), (EN.Certificate.SharedKeys.v01524, maskMove6), (EN.Certificate.SharedKeys.v01626, maskMove7), (EN.Certificate.SharedKeys.v01778, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-110403) 16777216, #[(⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00118, maskMove9), (EN.Certificate.SharedKeys.v00813, maskMove10), (EN.Certificate.SharedKeys.v00948, maskMove3), (EN.Certificate.SharedKeys.v01276, maskMove11), (EN.Certificate.SharedKeys.v01524, maskMove4), (EN.Certificate.SharedKeys.v01378, maskMove12), (EN.Certificate.SharedKeys.v01626, maskMove7), (EN.Certificate.SharedKeys.v01697, maskMove13), (EN.Certificate.SharedKeys.v01778, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-110403) 16777216, #[(⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1062701) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00122, maskMove0), (EN.Certificate.SharedKeys.v00752, maskMove14), (EN.Certificate.SharedKeys.v00879, maskMove2), (EN.Certificate.SharedKeys.v01276, maskMove11), (EN.Certificate.SharedKeys.v01524, maskMove4), (EN.Certificate.SharedKeys.v01276, maskMove15), (EN.Certificate.SharedKeys.v01524, maskMove6), (EN.Certificate.SharedKeys.v01697, maskMove13), (EN.Certificate.SharedKeys.v01778, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-507889) 16777216, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00245, maskMove16), (EN.Certificate.SharedKeys.v00817, maskMove17), (EN.Certificate.SharedKeys.v01253, maskMove18), (EN.Certificate.SharedKeys.v01383, maskMove19), (EN.Certificate.SharedKeys.v02160, maskMove20), (EN.Certificate.SharedKeys.v01964, maskMove21), (EN.Certificate.SharedKeys.v02249, maskMove22), (EN.Certificate.SharedKeys.v02732, maskMove23), (EN.Certificate.SharedKeys.v03065, maskMove24)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1804185) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00241, maskMove16), (EN.Certificate.SharedKeys.v00867, maskMove25), (EN.Certificate.SharedKeys.v01253, maskMove18), (EN.Certificate.SharedKeys.v01912, maskMove26), (EN.Certificate.SharedKeys.v02160, maskMove20), (EN.Certificate.SharedKeys.v01415, maskMove27), (EN.Certificate.SharedKeys.v02249, maskMove22), (EN.Certificate.SharedKeys.v02775, maskMove28), (EN.Certificate.SharedKeys.v03065, maskMove24)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-229375) 4194304, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00238, maskMove16), (EN.Certificate.SharedKeys.v01088, maskMove29), (EN.Certificate.SharedKeys.v01383, maskMove19), (EN.Certificate.SharedKeys.v01912, maskMove26), (EN.Certificate.SharedKeys.v02160, maskMove20), (EN.Certificate.SharedKeys.v02516, maskMove30), (EN.Certificate.SharedKeys.v02732, maskMove23), (EN.Certificate.SharedKeys.v02775, maskMove28), (EN.Certificate.SharedKeys.v03065, maskMove24)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5920095) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00236, maskMove16), (EN.Certificate.SharedKeys.v01003, maskMove31), (EN.Certificate.SharedKeys.v01964, maskMove21), (EN.Certificate.SharedKeys.v01415, maskMove27), (EN.Certificate.SharedKeys.v02249, maskMove22), (EN.Certificate.SharedKeys.v02516, maskMove30), (EN.Certificate.SharedKeys.v02732, maskMove23), (EN.Certificate.SharedKeys.v02775, maskMove28), (EN.Certificate.SharedKeys.v03065, maskMove24)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1641859) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00818, maskMove17), (EN.Certificate.SharedKeys.v03812, maskMove32), (EN.Certificate.SharedKeys.v04024, maskMove33), (EN.Certificate.SharedKeys.v04099, maskMove34), (EN.Certificate.SharedKeys.v04597, maskMove35), (EN.Certificate.SharedKeys.v04783, maskMove36), (EN.Certificate.SharedKeys.v05305, maskMove37), (EN.Certificate.SharedKeys.v05582, maskMove38), (EN.Certificate.SharedKeys.v06509, maskMove39), (EN.Certificate.SharedKeys.v04819, maskMove40), (EN.Certificate.SharedKeys.v05342, maskMove41), (EN.Certificate.SharedKeys.v05618, maskMove42), (EN.Certificate.SharedKeys.v06552, maskMove43), (EN.Certificate.SharedKeys.v07156, maskMove44), (EN.Certificate.SharedKeys.v07529, maskMove45), (EN.Certificate.SharedKeys.v07679, maskMove46), (EN.Certificate.SharedKeys.v08042, maskMove47)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-150547) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00804, maskMove17), (EN.Certificate.SharedKeys.v04730, maskMove48), (EN.Certificate.SharedKeys.v04819, maskMove40), (EN.Certificate.SharedKeys.v05047, maskMove49), (EN.Certificate.SharedKeys.v05342, maskMove41), (EN.Certificate.SharedKeys.v05451, maskMove50), (EN.Certificate.SharedKeys.v05618, maskMove42), (EN.Certificate.SharedKeys.v06300, maskMove51), (EN.Certificate.SharedKeys.v06552, maskMove43), (EN.Certificate.SharedKeys.v07038, maskMove52), (EN.Certificate.SharedKeys.v07156, maskMove44), (EN.Certificate.SharedKeys.v07439, maskMove53), (EN.Certificate.SharedKeys.v07529, maskMove45), (EN.Certificate.SharedKeys.v07595, maskMove54), (EN.Certificate.SharedKeys.v07679, maskMove46), (EN.Certificate.SharedKeys.v07842, maskMove55), (EN.Certificate.SharedKeys.v08042, maskMove47)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-729693) 16777216, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00813, maskMove17), (EN.Certificate.SharedKeys.v03883, maskMove56), (EN.Certificate.SharedKeys.v04024, maskMove33), (EN.Certificate.SharedKeys.v04515, maskMove57), (EN.Certificate.SharedKeys.v04597, maskMove35), (EN.Certificate.SharedKeys.v05013, maskMove58), (EN.Certificate.SharedKeys.v05305, maskMove37), (EN.Certificate.SharedKeys.v06257, maskMove59), (EN.Certificate.SharedKeys.v06509, maskMove39), (EN.Certificate.SharedKeys.v05047, maskMove49), (EN.Certificate.SharedKeys.v05342, maskMove41), (EN.Certificate.SharedKeys.v06300, maskMove51), (EN.Certificate.SharedKeys.v06552, maskMove43), (EN.Certificate.SharedKeys.v07439, maskMove53), (EN.Certificate.SharedKeys.v07529, maskMove45), (EN.Certificate.SharedKeys.v07842, maskMove55), (EN.Certificate.SharedKeys.v08042, maskMove47)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (128491) 4194304, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00809, maskMove17), (EN.Certificate.SharedKeys.v03923, maskMove60), (EN.Certificate.SharedKeys.v04099, maskMove34), (EN.Certificate.SharedKeys.v04515, maskMove57), (EN.Certificate.SharedKeys.v04597, maskMove35), (EN.Certificate.SharedKeys.v05410, maskMove61), (EN.Certificate.SharedKeys.v05582, maskMove38), (EN.Certificate.SharedKeys.v06257, maskMove59), (EN.Certificate.SharedKeys.v06509, maskMove39), (EN.Certificate.SharedKeys.v05451, maskMove50), (EN.Certificate.SharedKeys.v05618, maskMove42), (EN.Certificate.SharedKeys.v06300, maskMove51), (EN.Certificate.SharedKeys.v06552, maskMove43), (EN.Certificate.SharedKeys.v07595, maskMove54), (EN.Certificate.SharedKeys.v07679, maskMove46), (EN.Certificate.SharedKeys.v07842, maskMove55), (EN.Certificate.SharedKeys.v08042, maskMove47)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1839385) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00806, maskMove17), (EN.Certificate.SharedKeys.v04695, maskMove62), (EN.Certificate.SharedKeys.v04783, maskMove36), (EN.Certificate.SharedKeys.v05013, maskMove58), (EN.Certificate.SharedKeys.v05305, maskMove37), (EN.Certificate.SharedKeys.v05410, maskMove61), (EN.Certificate.SharedKeys.v05582, maskMove38), (EN.Certificate.SharedKeys.v06257, maskMove59), (EN.Certificate.SharedKeys.v06509, maskMove39), (EN.Certificate.SharedKeys.v07038, maskMove52), (EN.Certificate.SharedKeys.v07156, maskMove44), (EN.Certificate.SharedKeys.v07439, maskMove53), (EN.Certificate.SharedKeys.v07529, maskMove45), (EN.Certificate.SharedKeys.v07595, maskMove54), (EN.Certificate.SharedKeys.v07679, maskMove46), (EN.Certificate.SharedKeys.v07842, maskMove55), (EN.Certificate.SharedKeys.v08042, maskMove47)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (788303) 67108864, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04731, maskMove63), (EN.Certificate.SharedKeys.v16181, maskMove64), (EN.Certificate.SharedKeys.v16712, maskMove65), (EN.Certificate.SharedKeys.v16712, maskMove66), (EN.Certificate.SharedKeys.v17954, maskMove67), (EN.Certificate.SharedKeys.v16784, maskMove68), (EN.Certificate.SharedKeys.v18104, maskMove69), (EN.Certificate.SharedKeys.v21656, maskMove70), (EN.Certificate.SharedKeys.v21882, maskMove71), (EN.Certificate.SharedKeys.v16784, maskMove72), (EN.Certificate.SharedKeys.v21656, maskMove73), (EN.Certificate.SharedKeys.v18104, maskMove74), (EN.Certificate.SharedKeys.v21882, maskMove75), (EN.Certificate.SharedKeys.v18289, maskMove76), (EN.Certificate.SharedKeys.v22250, maskMove77), (EN.Certificate.SharedKeys.v22250, maskMove78), (EN.Certificate.SharedKeys.v24252, maskMove79), (EN.Certificate.SharedKeys.v21762, maskMove80), (EN.Certificate.SharedKeys.v21855, maskMove81), (EN.Certificate.SharedKeys.v21855, maskMove82), (EN.Certificate.SharedKeys.v22498, maskMove83), (EN.Certificate.SharedKeys.v24501, maskMove84), (EN.Certificate.SharedKeys.v24668, maskMove85), (EN.Certificate.SharedKeys.v24750, maskMove86), (EN.Certificate.SharedKeys.v24850, maskMove87), (EN.Certificate.SharedKeys.v24501, maskMove88), (EN.Certificate.SharedKeys.v24750, maskMove89), (EN.Certificate.SharedKeys.v24668, maskMove90), (EN.Certificate.SharedKeys.v24850, maskMove91), (EN.Certificate.SharedKeys.v24881, maskMove92), (EN.Certificate.SharedKeys.v24980, maskMove93), (EN.Certificate.SharedKeys.v24980, maskMove94), (EN.Certificate.SharedKeys.v25051, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-597275) 16777216, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04730, maskMove63), (EN.Certificate.SharedKeys.v16227, maskMove96), (EN.Certificate.SharedKeys.v16712, maskMove65), (EN.Certificate.SharedKeys.v16874, maskMove97), (EN.Certificate.SharedKeys.v17954, maskMove67), (EN.Certificate.SharedKeys.v17985, maskMove98), (EN.Certificate.SharedKeys.v18104, maskMove69), (EN.Certificate.SharedKeys.v21813, maskMove99), (EN.Certificate.SharedKeys.v21882, maskMove71), (EN.Certificate.SharedKeys.v21632, maskMove100), (EN.Certificate.SharedKeys.v21656, maskMove73), (EN.Certificate.SharedKeys.v21813, maskMove101), (EN.Certificate.SharedKeys.v21882, maskMove75), (EN.Certificate.SharedKeys.v22160, maskMove102), (EN.Certificate.SharedKeys.v22250, maskMove77), (EN.Certificate.SharedKeys.v24221, maskMove103), (EN.Certificate.SharedKeys.v24252, maskMove79), (EN.Certificate.SharedKeys.v18080, maskMove104), (EN.Certificate.SharedKeys.v21855, maskMove81), (EN.Certificate.SharedKeys.v18840, maskMove105), (EN.Certificate.SharedKeys.v22498, maskMove83), (EN.Certificate.SharedKeys.v24641, maskMove106), (EN.Certificate.SharedKeys.v24668, maskMove85), (EN.Certificate.SharedKeys.v24795, maskMove107), (EN.Certificate.SharedKeys.v24850, maskMove87), (EN.Certificate.SharedKeys.v24705, maskMove108), (EN.Certificate.SharedKeys.v24750, maskMove89), (EN.Certificate.SharedKeys.v24795, maskMove109), (EN.Certificate.SharedKeys.v24850, maskMove91), (EN.Certificate.SharedKeys.v24925, maskMove110), (EN.Certificate.SharedKeys.v24980, maskMove93), (EN.Certificate.SharedKeys.v25013, maskMove111), (EN.Certificate.SharedKeys.v25051, maskMove95)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-597275) 16777216, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04730, maskMove63), (EN.Certificate.SharedKeys.v16227, maskMove96), (EN.Certificate.SharedKeys.v16712, maskMove65), (EN.Certificate.SharedKeys.v16874, maskMove97), (EN.Certificate.SharedKeys.v17954, maskMove67), (EN.Certificate.SharedKeys.v17985, maskMove98), (EN.Certificate.SharedKeys.v18104, maskMove69), (EN.Certificate.SharedKeys.v21813, maskMove99), (EN.Certificate.SharedKeys.v21882, maskMove71), (EN.Certificate.SharedKeys.v21632, maskMove100), (EN.Certificate.SharedKeys.v21656, maskMove73), (EN.Certificate.SharedKeys.v21813, maskMove101), (EN.Certificate.SharedKeys.v21882, maskMove75), (EN.Certificate.SharedKeys.v22160, maskMove102), (EN.Certificate.SharedKeys.v22250, maskMove77), (EN.Certificate.SharedKeys.v24221, maskMove103), (EN.Certificate.SharedKeys.v24252, maskMove79), (EN.Certificate.SharedKeys.v18080, maskMove104), (EN.Certificate.SharedKeys.v21855, maskMove81), (EN.Certificate.SharedKeys.v18840, maskMove105), (EN.Certificate.SharedKeys.v22498, maskMove83), (EN.Certificate.SharedKeys.v24641, maskMove106), (EN.Certificate.SharedKeys.v24668, maskMove85), (EN.Certificate.SharedKeys.v24795, maskMove107), (EN.Certificate.SharedKeys.v24850, maskMove87), (EN.Certificate.SharedKeys.v24705, maskMove108), (EN.Certificate.SharedKeys.v24750, maskMove89), (EN.Certificate.SharedKeys.v24795, maskMove109), (EN.Certificate.SharedKeys.v24850, maskMove91), (EN.Certificate.SharedKeys.v24925, maskMove110), (EN.Certificate.SharedKeys.v24980, maskMove93), (EN.Certificate.SharedKeys.v25013, maskMove111), (EN.Certificate.SharedKeys.v25051, maskMove95)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03952
end
