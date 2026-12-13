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
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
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
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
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
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (205) 32768, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00052, maskMove0), (EN.Certificate.SharedKeys.v00181, maskMove1), (EN.Certificate.SharedKeys.v00329, maskMove2), (EN.Certificate.SharedKeys.v00490, maskMove3), (EN.Certificate.SharedKeys.v00611, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-7234239) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00203, maskMove5), (EN.Certificate.SharedKeys.v00771, maskMove6), (EN.Certificate.SharedKeys.v01144, maskMove7), (EN.Certificate.SharedKeys.v01319, maskMove8), (EN.Certificate.SharedKeys.v02068, maskMove9), (EN.Certificate.SharedKeys.v01865, maskMove10), (EN.Certificate.SharedKeys.v02108, maskMove11), (EN.Certificate.SharedKeys.v02647, maskMove12), (EN.Certificate.SharedKeys.v03037, maskMove13)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (3708461) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00187, maskMove5), (EN.Certificate.SharedKeys.v01028, maskMove14), (EN.Certificate.SharedKeys.v01319, maskMove8), (EN.Certificate.SharedKeys.v01851, maskMove15), (EN.Certificate.SharedKeys.v02068, maskMove9), (EN.Certificate.SharedKeys.v02530, maskMove16), (EN.Certificate.SharedKeys.v02647, maskMove12), (EN.Certificate.SharedKeys.v02697, maskMove17), (EN.Certificate.SharedKeys.v03037, maskMove13)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2493877) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00193, maskMove5), (EN.Certificate.SharedKeys.v00787, maskMove18), (EN.Certificate.SharedKeys.v01144, maskMove7), (EN.Certificate.SharedKeys.v01851, maskMove15), (EN.Certificate.SharedKeys.v02068, maskMove9), (EN.Certificate.SharedKeys.v01331, maskMove19), (EN.Certificate.SharedKeys.v02108, maskMove11), (EN.Certificate.SharedKeys.v02697, maskMove17), (EN.Certificate.SharedKeys.v03037, maskMove13)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1873851) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00185, maskMove5), (EN.Certificate.SharedKeys.v01040, maskMove20), (EN.Certificate.SharedKeys.v01865, maskMove10), (EN.Certificate.SharedKeys.v01331, maskMove19), (EN.Certificate.SharedKeys.v02108, maskMove11), (EN.Certificate.SharedKeys.v02530, maskMove16), (EN.Certificate.SharedKeys.v02647, maskMove12), (EN.Certificate.SharedKeys.v02697, maskMove17), (EN.Certificate.SharedKeys.v03037, maskMove13)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1024663) 16777216, #[(⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01035, maskMove21), (EN.Certificate.SharedKeys.v03906, maskMove22), (EN.Certificate.SharedKeys.v04224, maskMove23), (EN.Certificate.SharedKeys.v05082, maskMove24), (EN.Certificate.SharedKeys.v05836, maskMove25), (EN.Certificate.SharedKeys.v05426, maskMove26), (EN.Certificate.SharedKeys.v06266, maskMove27), (EN.Certificate.SharedKeys.v08243, maskMove28), (EN.Certificate.SharedKeys.v08721, maskMove29), (EN.Certificate.SharedKeys.v06038, maskMove30), (EN.Certificate.SharedKeys.v06369, maskMove31), (EN.Certificate.SharedKeys.v08624, maskMove32), (EN.Certificate.SharedKeys.v08895, maskMove33), (EN.Certificate.SharedKeys.v09544, maskMove34), (EN.Certificate.SharedKeys.v09715, maskMove35), (EN.Certificate.SharedKeys.v09990, maskMove36), (EN.Certificate.SharedKeys.v10187, maskMove37)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (502505) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 692, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01023, maskMove21), (EN.Certificate.SharedKeys.v04948, maskMove38), (EN.Certificate.SharedKeys.v05426, maskMove26), (EN.Certificate.SharedKeys.v05977, maskMove39), (EN.Certificate.SharedKeys.v06266, maskMove27), (EN.Certificate.SharedKeys.v07035, maskMove40), (EN.Certificate.SharedKeys.v08243, maskMove28), (EN.Certificate.SharedKeys.v08546, maskMove41), (EN.Certificate.SharedKeys.v08721, maskMove29), (EN.Certificate.SharedKeys.v09498, maskMove42), (EN.Certificate.SharedKeys.v09544, maskMove34), (EN.Certificate.SharedKeys.v09608, maskMove43), (EN.Certificate.SharedKeys.v09715, maskMove35), (EN.Certificate.SharedKeys.v09790, maskMove44), (EN.Certificate.SharedKeys.v09990, maskMove36), (EN.Certificate.SharedKeys.v10038, maskMove45), (EN.Certificate.SharedKeys.v10187, maskMove37)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-22631) 262144, #[(⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01030, maskMove21), (EN.Certificate.SharedKeys.v03956, maskMove46), (EN.Certificate.SharedKeys.v04224, maskMove23), (EN.Certificate.SharedKeys.v05179, maskMove47), (EN.Certificate.SharedKeys.v05836, maskMove25), (EN.Certificate.SharedKeys.v05977, maskMove39), (EN.Certificate.SharedKeys.v06266, maskMove27), (EN.Certificate.SharedKeys.v08546, maskMove41), (EN.Certificate.SharedKeys.v08721, maskMove29), (EN.Certificate.SharedKeys.v05472, maskMove48), (EN.Certificate.SharedKeys.v06369, maskMove31), (EN.Certificate.SharedKeys.v08326, maskMove49), (EN.Certificate.SharedKeys.v08895, maskMove33), (EN.Certificate.SharedKeys.v09608, maskMove43), (EN.Certificate.SharedKeys.v09715, maskMove35), (EN.Certificate.SharedKeys.v10038, maskMove45), (EN.Certificate.SharedKeys.v10187, maskMove37)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1030799) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01026, maskMove21), (EN.Certificate.SharedKeys.v04716, maskMove50), (EN.Certificate.SharedKeys.v05082, maskMove24), (EN.Certificate.SharedKeys.v05179, maskMove47), (EN.Certificate.SharedKeys.v05836, maskMove25), (EN.Certificate.SharedKeys.v07035, maskMove40), (EN.Certificate.SharedKeys.v08243, maskMove28), (EN.Certificate.SharedKeys.v08546, maskMove41), (EN.Certificate.SharedKeys.v08721, maskMove29), (EN.Certificate.SharedKeys.v07053, maskMove51), (EN.Certificate.SharedKeys.v08624, maskMove32), (EN.Certificate.SharedKeys.v08326, maskMove49), (EN.Certificate.SharedKeys.v08895, maskMove33), (EN.Certificate.SharedKeys.v09790, maskMove44), (EN.Certificate.SharedKeys.v09990, maskMove36), (EN.Certificate.SharedKeys.v10038, maskMove45), (EN.Certificate.SharedKeys.v10187, maskMove37)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4274449) 33554432, #[(⟨5, 58, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01022, maskMove21), (EN.Certificate.SharedKeys.v04963, maskMove52), (EN.Certificate.SharedKeys.v06038, maskMove30), (EN.Certificate.SharedKeys.v05472, maskMove48), (EN.Certificate.SharedKeys.v06369, maskMove31), (EN.Certificate.SharedKeys.v07053, maskMove51), (EN.Certificate.SharedKeys.v08624, maskMove32), (EN.Certificate.SharedKeys.v08326, maskMove49), (EN.Certificate.SharedKeys.v08895, maskMove33), (EN.Certificate.SharedKeys.v09498, maskMove42), (EN.Certificate.SharedKeys.v09544, maskMove34), (EN.Certificate.SharedKeys.v09608, maskMove43), (EN.Certificate.SharedKeys.v09715, maskMove35), (EN.Certificate.SharedKeys.v09790, maskMove44), (EN.Certificate.SharedKeys.v09990, maskMove36), (EN.Certificate.SharedKeys.v10038, maskMove45), (EN.Certificate.SharedKeys.v10187, maskMove37)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1098267) 33554432, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04949, maskMove53), (EN.Certificate.SharedKeys.v16245, maskMove54), (EN.Certificate.SharedKeys.v16898, maskMove55), (EN.Certificate.SharedKeys.v17016, maskMove56), (EN.Certificate.SharedKeys.v18440, maskMove57), (EN.Certificate.SharedKeys.v17993, maskMove58), (EN.Certificate.SharedKeys.v18454, maskMove59), (EN.Certificate.SharedKeys.v21905, maskMove60), (EN.Certificate.SharedKeys.v22532, maskMove61), (EN.Certificate.SharedKeys.v18202, maskMove62), (EN.Certificate.SharedKeys.v22154, maskMove63), (EN.Certificate.SharedKeys.v19026, maskMove64), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v25622, maskMove66), (EN.Certificate.SharedKeys.v25748, maskMove67), (EN.Certificate.SharedKeys.v25992, maskMove68), (EN.Certificate.SharedKeys.v26553, maskMove69), (EN.Certificate.SharedKeys.v22041, maskMove70), (EN.Certificate.SharedKeys.v22169, maskMove71), (EN.Certificate.SharedKeys.v24684, maskMove72), (EN.Certificate.SharedKeys.v25769, maskMove73), (EN.Certificate.SharedKeys.v22669, maskMove74), (EN.Certificate.SharedKeys.v22743, maskMove75), (EN.Certificate.SharedKeys.v26537, maskMove76), (EN.Certificate.SharedKeys.v26592, maskMove77), (EN.Certificate.SharedKeys.v27404, maskMove78), (EN.Certificate.SharedKeys.v27436, maskMove79), (EN.Certificate.SharedKeys.v27496, maskMove80), (EN.Certificate.SharedKeys.v27596, maskMove81), (EN.Certificate.SharedKeys.v27550, maskMove82), (EN.Certificate.SharedKeys.v27605, maskMove83), (EN.Certificate.SharedKeys.v27676, maskMove84), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1707145) 33554432, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04948, maskMove53), (EN.Certificate.SharedKeys.v16255, maskMove86), (EN.Certificate.SharedKeys.v16898, maskMove55), (EN.Certificate.SharedKeys.v18010, maskMove87), (EN.Certificate.SharedKeys.v18440, maskMove57), (EN.Certificate.SharedKeys.v17027, maskMove88), (EN.Certificate.SharedKeys.v18454, maskMove59), (EN.Certificate.SharedKeys.v21917, maskMove89), (EN.Certificate.SharedKeys.v22532, maskMove61), (EN.Certificate.SharedKeys.v22029, maskMove90), (EN.Certificate.SharedKeys.v22154, maskMove63), (EN.Certificate.SharedKeys.v22655, maskMove91), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v24699, maskMove92), (EN.Certificate.SharedKeys.v25748, maskMove67), (EN.Certificate.SharedKeys.v26498, maskMove93), (EN.Certificate.SharedKeys.v26553, maskMove69), (EN.Certificate.SharedKeys.v18212, maskMove94), (EN.Certificate.SharedKeys.v22169, maskMove71), (EN.Certificate.SharedKeys.v25633, maskMove95), (EN.Certificate.SharedKeys.v25769, maskMove73), (EN.Certificate.SharedKeys.v19046, maskMove96), (EN.Certificate.SharedKeys.v22743, maskMove75), (EN.Certificate.SharedKeys.v26023, maskMove97), (EN.Certificate.SharedKeys.v26592, maskMove77), (EN.Certificate.SharedKeys.v27416, maskMove98), (EN.Certificate.SharedKeys.v27436, maskMove79), (EN.Certificate.SharedKeys.v27541, maskMove99), (EN.Certificate.SharedKeys.v27596, maskMove81), (EN.Certificate.SharedKeys.v27505, maskMove100), (EN.Certificate.SharedKeys.v27605, maskMove83), (EN.Certificate.SharedKeys.v27685, maskMove101), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (3125633) 67108864, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04947, maskMove53), (EN.Certificate.SharedKeys.v16689, maskMove102), (EN.Certificate.SharedKeys.v17016, maskMove56), (EN.Certificate.SharedKeys.v18010, maskMove87), (EN.Certificate.SharedKeys.v18440, maskMove57), (EN.Certificate.SharedKeys.v21786, maskMove103), (EN.Certificate.SharedKeys.v21905, maskMove60), (EN.Certificate.SharedKeys.v21917, maskMove89), (EN.Certificate.SharedKeys.v22532, maskMove61), (EN.Certificate.SharedKeys.v18921, maskMove104), (EN.Certificate.SharedKeys.v19026, maskMove64), (EN.Certificate.SharedKeys.v22655, maskMove91), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v25959, maskMove105), (EN.Certificate.SharedKeys.v25992, maskMove68), (EN.Certificate.SharedKeys.v26498, maskMove93), (EN.Certificate.SharedKeys.v26553, maskMove69), (EN.Certificate.SharedKeys.v24474, maskMove106), (EN.Certificate.SharedKeys.v24684, maskMove72), (EN.Certificate.SharedKeys.v25633, maskMove95), (EN.Certificate.SharedKeys.v25769, maskMove73), (EN.Certificate.SharedKeys.v25977, maskMove107), (EN.Certificate.SharedKeys.v26537, maskMove76), (EN.Certificate.SharedKeys.v26023, maskMove97), (EN.Certificate.SharedKeys.v26592, maskMove77), (EN.Certificate.SharedKeys.v27462, maskMove108), (EN.Certificate.SharedKeys.v27496, maskMove80), (EN.Certificate.SharedKeys.v27541, maskMove99), (EN.Certificate.SharedKeys.v27596, maskMove81), (EN.Certificate.SharedKeys.v27627, maskMove109), (EN.Certificate.SharedKeys.v27676, maskMove84), (EN.Certificate.SharedKeys.v27685, maskMove101), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1648597) 67108864, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04946, maskMove53), (EN.Certificate.SharedKeys.v16678, maskMove110), (EN.Certificate.SharedKeys.v17993, maskMove58), (EN.Certificate.SharedKeys.v17027, maskMove88), (EN.Certificate.SharedKeys.v18454, maskMove59), (EN.Certificate.SharedKeys.v21786, maskMove103), (EN.Certificate.SharedKeys.v21905, maskMove60), (EN.Certificate.SharedKeys.v21917, maskMove89), (EN.Certificate.SharedKeys.v22532, maskMove61), (EN.Certificate.SharedKeys.v24466, maskMove111), (EN.Certificate.SharedKeys.v25622, maskMove66), (EN.Certificate.SharedKeys.v24699, maskMove92), (EN.Certificate.SharedKeys.v25748, maskMove67), (EN.Certificate.SharedKeys.v25959, maskMove105), (EN.Certificate.SharedKeys.v25992, maskMove68), (EN.Certificate.SharedKeys.v26498, maskMove93), (EN.Certificate.SharedKeys.v26553, maskMove69), (EN.Certificate.SharedKeys.v18932, maskMove112), (EN.Certificate.SharedKeys.v22669, maskMove74), (EN.Certificate.SharedKeys.v19046, maskMove96), (EN.Certificate.SharedKeys.v22743, maskMove75), (EN.Certificate.SharedKeys.v25977, maskMove107), (EN.Certificate.SharedKeys.v26537, maskMove76), (EN.Certificate.SharedKeys.v26023, maskMove97), (EN.Certificate.SharedKeys.v26592, maskMove77), (EN.Certificate.SharedKeys.v27454, maskMove113), (EN.Certificate.SharedKeys.v27550, maskMove82), (EN.Certificate.SharedKeys.v27505, maskMove100), (EN.Certificate.SharedKeys.v27605, maskMove83), (EN.Certificate.SharedKeys.v27627, maskMove109), (EN.Certificate.SharedKeys.v27676, maskMove84), (EN.Certificate.SharedKeys.v27685, maskMove101), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (889949) 33554432, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04945, maskMove53), (EN.Certificate.SharedKeys.v17964, maskMove114), (EN.Certificate.SharedKeys.v18202, maskMove62), (EN.Certificate.SharedKeys.v22029, maskMove90), (EN.Certificate.SharedKeys.v22154, maskMove63), (EN.Certificate.SharedKeys.v18921, maskMove104), (EN.Certificate.SharedKeys.v19026, maskMove64), (EN.Certificate.SharedKeys.v22655, maskMove91), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v24466, maskMove111), (EN.Certificate.SharedKeys.v25622, maskMove66), (EN.Certificate.SharedKeys.v24699, maskMove92), (EN.Certificate.SharedKeys.v25748, maskMove67), (EN.Certificate.SharedKeys.v25959, maskMove105), (EN.Certificate.SharedKeys.v25992, maskMove68), (EN.Certificate.SharedKeys.v26498, maskMove93), (EN.Certificate.SharedKeys.v26553, maskMove69), (EN.Certificate.SharedKeys.v27395, maskMove115), (EN.Certificate.SharedKeys.v27404, maskMove78), (EN.Certificate.SharedKeys.v27416, maskMove98), (EN.Certificate.SharedKeys.v27436, maskMove79), (EN.Certificate.SharedKeys.v27462, maskMove108), (EN.Certificate.SharedKeys.v27496, maskMove80), (EN.Certificate.SharedKeys.v27541, maskMove99), (EN.Certificate.SharedKeys.v27596, maskMove81), (EN.Certificate.SharedKeys.v27454, maskMove113), (EN.Certificate.SharedKeys.v27550, maskMove82), (EN.Certificate.SharedKeys.v27505, maskMove100), (EN.Certificate.SharedKeys.v27605, maskMove83), (EN.Certificate.SharedKeys.v27627, maskMove109), (EN.Certificate.SharedKeys.v27676, maskMove84), (EN.Certificate.SharedKeys.v27685, maskMove101), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3024611) 67108864, #[(⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04944, maskMove53), (EN.Certificate.SharedKeys.v17968, maskMove116), (EN.Certificate.SharedKeys.v22041, maskMove70), (EN.Certificate.SharedKeys.v18212, maskMove94), (EN.Certificate.SharedKeys.v22169, maskMove71), (EN.Certificate.SharedKeys.v24474, maskMove106), (EN.Certificate.SharedKeys.v24684, maskMove72), (EN.Certificate.SharedKeys.v25633, maskMove95), (EN.Certificate.SharedKeys.v25769, maskMove73), (EN.Certificate.SharedKeys.v18932, maskMove112), (EN.Certificate.SharedKeys.v22669, maskMove74), (EN.Certificate.SharedKeys.v19046, maskMove96), (EN.Certificate.SharedKeys.v22743, maskMove75), (EN.Certificate.SharedKeys.v25977, maskMove107), (EN.Certificate.SharedKeys.v26537, maskMove76), (EN.Certificate.SharedKeys.v26023, maskMove97), (EN.Certificate.SharedKeys.v26592, maskMove77), (EN.Certificate.SharedKeys.v27395, maskMove115), (EN.Certificate.SharedKeys.v27404, maskMove78), (EN.Certificate.SharedKeys.v27416, maskMove98), (EN.Certificate.SharedKeys.v27436, maskMove79), (EN.Certificate.SharedKeys.v27462, maskMove108), (EN.Certificate.SharedKeys.v27496, maskMove80), (EN.Certificate.SharedKeys.v27541, maskMove99), (EN.Certificate.SharedKeys.v27596, maskMove81), (EN.Certificate.SharedKeys.v27454, maskMove113), (EN.Certificate.SharedKeys.v27550, maskMove82), (EN.Certificate.SharedKeys.v27505, maskMove100), (EN.Certificate.SharedKeys.v27605, maskMove83), (EN.Certificate.SharedKeys.v27627, maskMove109), (EN.Certificate.SharedKeys.v27676, maskMove84), (EN.Certificate.SharedKeys.v27685, maskMove101), (EN.Certificate.SharedKeys.v27718, maskMove85)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows04544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 789
  destination := 220
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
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
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-313633) 8388608, #[(⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00255, maskMove0), (EN.Certificate.SharedKeys.v01069, maskMove1), (EN.Certificate.SharedKeys.v01399, maskMove2), (EN.Certificate.SharedKeys.v01924, maskMove3), (EN.Certificate.SharedKeys.v02185, maskMove4), (EN.Certificate.SharedKeys.v02551, maskMove5), (EN.Certificate.SharedKeys.v02758, maskMove6), (EN.Certificate.SharedKeys.v02758, maskMove7), (EN.Certificate.SharedKeys.v03079, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-313633) 8388608, #[(⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00255, maskMove0), (EN.Certificate.SharedKeys.v01069, maskMove1), (EN.Certificate.SharedKeys.v01399, maskMove2), (EN.Certificate.SharedKeys.v01924, maskMove3), (EN.Certificate.SharedKeys.v02185, maskMove4), (EN.Certificate.SharedKeys.v02551, maskMove5), (EN.Certificate.SharedKeys.v02758, maskMove6), (EN.Certificate.SharedKeys.v02758, maskMove7), (EN.Certificate.SharedKeys.v03079, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-54359) 8388608, #[(⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 223, 6, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00260, maskMove0), (EN.Certificate.SharedKeys.v00847, maskMove9), (EN.Certificate.SharedKeys.v01262, maskMove10), (EN.Certificate.SharedKeys.v01399, maskMove2), (EN.Certificate.SharedKeys.v02185, maskMove4), (EN.Certificate.SharedKeys.v01924, maskMove11), (EN.Certificate.SharedKeys.v02185, maskMove12), (EN.Certificate.SharedKeys.v02758, maskMove6), (EN.Certificate.SharedKeys.v03079, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-54359) 8388608, #[(⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 223, 6, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00260, maskMove0), (EN.Certificate.SharedKeys.v00847, maskMove9), (EN.Certificate.SharedKeys.v01262, maskMove10), (EN.Certificate.SharedKeys.v01399, maskMove2), (EN.Certificate.SharedKeys.v02185, maskMove4), (EN.Certificate.SharedKeys.v01924, maskMove11), (EN.Certificate.SharedKeys.v02185, maskMove12), (EN.Certificate.SharedKeys.v02758, maskMove6), (EN.Certificate.SharedKeys.v03079, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1772043) 8388608, #[(⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01057, maskMove13), (EN.Certificate.SharedKeys.v04953, maskMove14), (EN.Certificate.SharedKeys.v05433, maskMove15), (EN.Certificate.SharedKeys.v05984, maskMove16), (EN.Certificate.SharedKeys.v06280, maskMove17), (EN.Certificate.SharedKeys.v07029, maskMove18), (EN.Certificate.SharedKeys.v08271, maskMove19), (EN.Certificate.SharedKeys.v08565, maskMove20), (EN.Certificate.SharedKeys.v08756, maskMove21), (EN.Certificate.SharedKeys.v09506, maskMove22), (EN.Certificate.SharedKeys.v09563, maskMove23), (EN.Certificate.SharedKeys.v09594, maskMove24), (EN.Certificate.SharedKeys.v09727, maskMove25), (EN.Certificate.SharedKeys.v09779, maskMove26), (EN.Certificate.SharedKeys.v10004, maskMove27), (EN.Certificate.SharedKeys.v10017, maskMove28), (EN.Certificate.SharedKeys.v10199, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (177737) 2097152, #[(⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 122, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01069, maskMove13), (EN.Certificate.SharedKeys.v03918, maskMove30), (EN.Certificate.SharedKeys.v04240, maskMove31), (EN.Certificate.SharedKeys.v05096, maskMove32), (EN.Certificate.SharedKeys.v05852, maskMove33), (EN.Certificate.SharedKeys.v05433, maskMove15), (EN.Certificate.SharedKeys.v06280, maskMove17), (EN.Certificate.SharedKeys.v08271, maskMove19), (EN.Certificate.SharedKeys.v08756, maskMove21), (EN.Certificate.SharedKeys.v06013, maskMove34), (EN.Certificate.SharedKeys.v06320, maskMove35), (EN.Certificate.SharedKeys.v08583, maskMove36), (EN.Certificate.SharedKeys.v08790, maskMove37), (EN.Certificate.SharedKeys.v09563, maskMove23), (EN.Certificate.SharedKeys.v09727, maskMove25), (EN.Certificate.SharedKeys.v10004, maskMove27), (EN.Certificate.SharedKeys.v10199, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-427597) 16777216, #[(⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01060, maskMove13), (EN.Certificate.SharedKeys.v04723, maskMove38), (EN.Certificate.SharedKeys.v05096, maskMove32), (EN.Certificate.SharedKeys.v05151, maskMove39), (EN.Certificate.SharedKeys.v05852, maskMove33), (EN.Certificate.SharedKeys.v07029, maskMove18), (EN.Certificate.SharedKeys.v08271, maskMove19), (EN.Certificate.SharedKeys.v08565, maskMove20), (EN.Certificate.SharedKeys.v08756, maskMove21), (EN.Certificate.SharedKeys.v07067, maskMove40), (EN.Certificate.SharedKeys.v08583, maskMove36), (EN.Certificate.SharedKeys.v08285, maskMove41), (EN.Certificate.SharedKeys.v08790, maskMove37), (EN.Certificate.SharedKeys.v09779, maskMove26), (EN.Certificate.SharedKeys.v10004, maskMove27), (EN.Certificate.SharedKeys.v10017, maskMove28), (EN.Certificate.SharedKeys.v10199, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-9536319) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01064, maskMove13), (EN.Certificate.SharedKeys.v03937, maskMove42), (EN.Certificate.SharedKeys.v04240, maskMove31), (EN.Certificate.SharedKeys.v05151, maskMove39), (EN.Certificate.SharedKeys.v05852, maskMove33), (EN.Certificate.SharedKeys.v05984, maskMove16), (EN.Certificate.SharedKeys.v06280, maskMove17), (EN.Certificate.SharedKeys.v08565, maskMove20), (EN.Certificate.SharedKeys.v08756, maskMove21), (EN.Certificate.SharedKeys.v05460, maskMove43), (EN.Certificate.SharedKeys.v06320, maskMove35), (EN.Certificate.SharedKeys.v08285, maskMove41), (EN.Certificate.SharedKeys.v08790, maskMove37), (EN.Certificate.SharedKeys.v09594, maskMove24), (EN.Certificate.SharedKeys.v09727, maskMove25), (EN.Certificate.SharedKeys.v10017, maskMove28), (EN.Certificate.SharedKeys.v10199, maskMove29)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (935707) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01056, maskMove13), (EN.Certificate.SharedKeys.v04980, maskMove44), (EN.Certificate.SharedKeys.v06013, maskMove34), (EN.Certificate.SharedKeys.v05460, maskMove43), (EN.Certificate.SharedKeys.v06320, maskMove35), (EN.Certificate.SharedKeys.v07067, maskMove40), (EN.Certificate.SharedKeys.v08583, maskMove36), (EN.Certificate.SharedKeys.v08285, maskMove41), (EN.Certificate.SharedKeys.v08790, maskMove37), (EN.Certificate.SharedKeys.v09506, maskMove22), (EN.Certificate.SharedKeys.v09563, maskMove23), (EN.Certificate.SharedKeys.v09594, maskMove24), (EN.Certificate.SharedKeys.v09727, maskMove25), (EN.Certificate.SharedKeys.v09779, maskMove26), (EN.Certificate.SharedKeys.v10004, maskMove27), (EN.Certificate.SharedKeys.v10017, maskMove28), (EN.Certificate.SharedKeys.v10199, maskMove29)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (12113) 8388608, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04953, maskMove45), (EN.Certificate.SharedKeys.v16246, maskMove46), (EN.Certificate.SharedKeys.v16899, maskMove47), (EN.Certificate.SharedKeys.v17017, maskMove48), (EN.Certificate.SharedKeys.v18441, maskMove49), (EN.Certificate.SharedKeys.v17994, maskMove50), (EN.Certificate.SharedKeys.v18441, maskMove51), (EN.Certificate.SharedKeys.v21906, maskMove52), (EN.Certificate.SharedKeys.v22533, maskMove53), (EN.Certificate.SharedKeys.v18205, maskMove54), (EN.Certificate.SharedKeys.v22155, maskMove55), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v25624, maskMove58), (EN.Certificate.SharedKeys.v25750, maskMove59), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v22030, maskMove62), (EN.Certificate.SharedKeys.v22155, maskMove63), (EN.Certificate.SharedKeys.v24691, maskMove64), (EN.Certificate.SharedKeys.v25750, maskMove65), (EN.Certificate.SharedKeys.v22656, maskMove66), (EN.Certificate.SharedKeys.v22721, maskMove67), (EN.Certificate.SharedKeys.v26503, maskMove68), (EN.Certificate.SharedKeys.v26558, maskMove69), (EN.Certificate.SharedKeys.v27407, maskMove70), (EN.Certificate.SharedKeys.v27437, maskMove71), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27542, maskMove74), (EN.Certificate.SharedKeys.v27597, maskMove75), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (12113) 8388608, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04953, maskMove45), (EN.Certificate.SharedKeys.v16246, maskMove46), (EN.Certificate.SharedKeys.v16899, maskMove47), (EN.Certificate.SharedKeys.v17017, maskMove48), (EN.Certificate.SharedKeys.v18441, maskMove49), (EN.Certificate.SharedKeys.v17994, maskMove50), (EN.Certificate.SharedKeys.v18441, maskMove51), (EN.Certificate.SharedKeys.v21906, maskMove52), (EN.Certificate.SharedKeys.v22533, maskMove53), (EN.Certificate.SharedKeys.v18205, maskMove54), (EN.Certificate.SharedKeys.v22155, maskMove55), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v25624, maskMove58), (EN.Certificate.SharedKeys.v25750, maskMove59), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v22030, maskMove62), (EN.Certificate.SharedKeys.v22155, maskMove63), (EN.Certificate.SharedKeys.v24691, maskMove64), (EN.Certificate.SharedKeys.v25750, maskMove65), (EN.Certificate.SharedKeys.v22656, maskMove66), (EN.Certificate.SharedKeys.v22721, maskMove67), (EN.Certificate.SharedKeys.v26503, maskMove68), (EN.Certificate.SharedKeys.v26558, maskMove69), (EN.Certificate.SharedKeys.v27407, maskMove70), (EN.Certificate.SharedKeys.v27437, maskMove71), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27542, maskMove74), (EN.Certificate.SharedKeys.v27597, maskMove75), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (112205) 8388608, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04952, maskMove45), (EN.Certificate.SharedKeys.v16676, maskMove78), (EN.Certificate.SharedKeys.v17017, maskMove48), (EN.Certificate.SharedKeys.v17994, maskMove79), (EN.Certificate.SharedKeys.v18441, maskMove49), (EN.Certificate.SharedKeys.v21787, maskMove80), (EN.Certificate.SharedKeys.v21906, maskMove52), (EN.Certificate.SharedKeys.v21906, maskMove81), (EN.Certificate.SharedKeys.v22533, maskMove53), (EN.Certificate.SharedKeys.v18922, maskMove82), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22656, maskMove83), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v25961, maskMove84), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26503, maskMove85), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v24465, maskMove86), (EN.Certificate.SharedKeys.v24691, maskMove64), (EN.Certificate.SharedKeys.v25624, maskMove87), (EN.Certificate.SharedKeys.v25750, maskMove65), (EN.Certificate.SharedKeys.v25961, maskMove88), (EN.Certificate.SharedKeys.v26503, maskMove68), (EN.Certificate.SharedKeys.v25996, maskMove89), (EN.Certificate.SharedKeys.v26558, maskMove69), (EN.Certificate.SharedKeys.v27452, maskMove90), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27542, maskMove91), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27628, maskMove92), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27677, maskMove93), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (112205) 8388608, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04952, maskMove45), (EN.Certificate.SharedKeys.v16676, maskMove78), (EN.Certificate.SharedKeys.v17017, maskMove48), (EN.Certificate.SharedKeys.v17994, maskMove79), (EN.Certificate.SharedKeys.v18441, maskMove49), (EN.Certificate.SharedKeys.v21787, maskMove80), (EN.Certificate.SharedKeys.v21906, maskMove52), (EN.Certificate.SharedKeys.v21906, maskMove81), (EN.Certificate.SharedKeys.v22533, maskMove53), (EN.Certificate.SharedKeys.v18922, maskMove82), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22656, maskMove83), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v25961, maskMove84), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26503, maskMove85), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v24465, maskMove86), (EN.Certificate.SharedKeys.v24691, maskMove64), (EN.Certificate.SharedKeys.v25624, maskMove87), (EN.Certificate.SharedKeys.v25750, maskMove65), (EN.Certificate.SharedKeys.v25961, maskMove88), (EN.Certificate.SharedKeys.v26503, maskMove68), (EN.Certificate.SharedKeys.v25996, maskMove89), (EN.Certificate.SharedKeys.v26558, maskMove69), (EN.Certificate.SharedKeys.v27452, maskMove90), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27542, maskMove91), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27628, maskMove92), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27677, maskMove93), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1722985) 67108864, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04951, maskMove45), (EN.Certificate.SharedKeys.v17967, maskMove94), (EN.Certificate.SharedKeys.v18205, maskMove54), (EN.Certificate.SharedKeys.v22030, maskMove95), (EN.Certificate.SharedKeys.v22155, maskMove55), (EN.Certificate.SharedKeys.v18922, maskMove82), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22656, maskMove83), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v24465, maskMove96), (EN.Certificate.SharedKeys.v25624, maskMove58), (EN.Certificate.SharedKeys.v24691, maskMove97), (EN.Certificate.SharedKeys.v25750, maskMove59), (EN.Certificate.SharedKeys.v25961, maskMove84), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26503, maskMove85), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v27397, maskMove98), (EN.Certificate.SharedKeys.v27407, maskMove70), (EN.Certificate.SharedKeys.v27407, maskMove99), (EN.Certificate.SharedKeys.v27437, maskMove71), (EN.Certificate.SharedKeys.v27452, maskMove90), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27542, maskMove91), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27452, maskMove100), (EN.Certificate.SharedKeys.v27542, maskMove74), (EN.Certificate.SharedKeys.v27497, maskMove101), (EN.Certificate.SharedKeys.v27597, maskMove75), (EN.Certificate.SharedKeys.v27628, maskMove92), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27677, maskMove93), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1722985) 67108864, #[(⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04951, maskMove45), (EN.Certificate.SharedKeys.v17967, maskMove94), (EN.Certificate.SharedKeys.v18205, maskMove54), (EN.Certificate.SharedKeys.v22030, maskMove95), (EN.Certificate.SharedKeys.v22155, maskMove55), (EN.Certificate.SharedKeys.v18922, maskMove82), (EN.Certificate.SharedKeys.v19028, maskMove56), (EN.Certificate.SharedKeys.v22656, maskMove83), (EN.Certificate.SharedKeys.v22721, maskMove57), (EN.Certificate.SharedKeys.v24465, maskMove96), (EN.Certificate.SharedKeys.v25624, maskMove58), (EN.Certificate.SharedKeys.v24691, maskMove97), (EN.Certificate.SharedKeys.v25750, maskMove59), (EN.Certificate.SharedKeys.v25961, maskMove84), (EN.Certificate.SharedKeys.v25996, maskMove60), (EN.Certificate.SharedKeys.v26503, maskMove85), (EN.Certificate.SharedKeys.v26558, maskMove61), (EN.Certificate.SharedKeys.v27397, maskMove98), (EN.Certificate.SharedKeys.v27407, maskMove70), (EN.Certificate.SharedKeys.v27407, maskMove99), (EN.Certificate.SharedKeys.v27437, maskMove71), (EN.Certificate.SharedKeys.v27452, maskMove90), (EN.Certificate.SharedKeys.v27497, maskMove72), (EN.Certificate.SharedKeys.v27542, maskMove91), (EN.Certificate.SharedKeys.v27597, maskMove73), (EN.Certificate.SharedKeys.v27452, maskMove100), (EN.Certificate.SharedKeys.v27542, maskMove74), (EN.Certificate.SharedKeys.v27497, maskMove101), (EN.Certificate.SharedKeys.v27597, maskMove75), (EN.Certificate.SharedKeys.v27628, maskMove92), (EN.Certificate.SharedKeys.v27677, maskMove76), (EN.Certificate.SharedKeys.v27677, maskMove93), (EN.Certificate.SharedKeys.v27719, maskMove77)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-789245) 2097152, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01096, maskMove13), (EN.Certificate.SharedKeys.v04960, maskMove102), (EN.Certificate.SharedKeys.v06009, maskMove34), (EN.Certificate.SharedKeys.v05457, maskMove43), (EN.Certificate.SharedKeys.v06315, maskMove35), (EN.Certificate.SharedKeys.v07089, maskMove40), (EN.Certificate.SharedKeys.v08591, maskMove36), (EN.Certificate.SharedKeys.v08293, maskMove103), (EN.Certificate.SharedKeys.v08798, maskMove37), (EN.Certificate.SharedKeys.v09503, maskMove104), (EN.Certificate.SharedKeys.v09587, maskMove23), (EN.Certificate.SharedKeys.v09589, maskMove24), (EN.Certificate.SharedKeys.v09740, maskMove25), (EN.Certificate.SharedKeys.v09797, maskMove105), (EN.Certificate.SharedKeys.v10024, maskMove27), (EN.Certificate.SharedKeys.v10025, maskMove28), (EN.Certificate.SharedKeys.v10212, maskMove29)]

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

end EN.Certificate.ReplayDegreeRows.Rows04560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-930229) 16777216, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01102, maskMove0), (EN.Certificate.SharedKeys.v03945, maskMove1), (EN.Certificate.SharedKeys.v04252, maskMove2), (EN.Certificate.SharedKeys.v05159, maskMove3), (EN.Certificate.SharedKeys.v05871, maskMove4), (EN.Certificate.SharedKeys.v06006, maskMove5), (EN.Certificate.SharedKeys.v06313, maskMove6), (EN.Certificate.SharedKeys.v08590, maskMove7), (EN.Certificate.SharedKeys.v08797, maskMove8), (EN.Certificate.SharedKeys.v05457, maskMove9), (EN.Certificate.SharedKeys.v06315, maskMove10), (EN.Certificate.SharedKeys.v08293, maskMove11), (EN.Certificate.SharedKeys.v08798, maskMove12), (EN.Certificate.SharedKeys.v09589, maskMove13), (EN.Certificate.SharedKeys.v09740, maskMove14), (EN.Certificate.SharedKeys.v10025, maskMove15), (EN.Certificate.SharedKeys.v10212, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-7241755) 33554432, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01099, maskMove0), (EN.Certificate.SharedKeys.v04748, maskMove17), (EN.Certificate.SharedKeys.v05158, maskMove18), (EN.Certificate.SharedKeys.v05159, maskMove3), (EN.Certificate.SharedKeys.v05871, maskMove4), (EN.Certificate.SharedKeys.v07087, maskMove19), (EN.Certificate.SharedKeys.v08292, maskMove20), (EN.Certificate.SharedKeys.v08590, maskMove7), (EN.Certificate.SharedKeys.v08797, maskMove8), (EN.Certificate.SharedKeys.v07089, maskMove21), (EN.Certificate.SharedKeys.v08591, maskMove22), (EN.Certificate.SharedKeys.v08293, maskMove11), (EN.Certificate.SharedKeys.v08798, maskMove12), (EN.Certificate.SharedKeys.v09797, maskMove23), (EN.Certificate.SharedKeys.v10024, maskMove24), (EN.Certificate.SharedKeys.v10025, maskMove15), (EN.Certificate.SharedKeys.v10212, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-18282577) 33554432, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01103, maskMove25), (EN.Certificate.SharedKeys.v03944, maskMove26), (EN.Certificate.SharedKeys.v04252, maskMove2), (EN.Certificate.SharedKeys.v05158, maskMove18), (EN.Certificate.SharedKeys.v05871, maskMove4), (EN.Certificate.SharedKeys.v05455, maskMove27), (EN.Certificate.SharedKeys.v06313, maskMove6), (EN.Certificate.SharedKeys.v08292, maskMove20), (EN.Certificate.SharedKeys.v08797, maskMove8), (EN.Certificate.SharedKeys.v06009, maskMove28), (EN.Certificate.SharedKeys.v06315, maskMove10), (EN.Certificate.SharedKeys.v08591, maskMove22), (EN.Certificate.SharedKeys.v08798, maskMove12), (EN.Certificate.SharedKeys.v09587, maskMove29), (EN.Certificate.SharedKeys.v09740, maskMove14), (EN.Certificate.SharedKeys.v10024, maskMove24), (EN.Certificate.SharedKeys.v10212, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2281563) 33554432, #[(⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01097, maskMove25), (EN.Certificate.SharedKeys.v04956, maskMove30), (EN.Certificate.SharedKeys.v05455, maskMove27), (EN.Certificate.SharedKeys.v06006, maskMove5), (EN.Certificate.SharedKeys.v06313, maskMove6), (EN.Certificate.SharedKeys.v07087, maskMove19), (EN.Certificate.SharedKeys.v08292, maskMove20), (EN.Certificate.SharedKeys.v08590, maskMove7), (EN.Certificate.SharedKeys.v08797, maskMove8), (EN.Certificate.SharedKeys.v09503, maskMove31), (EN.Certificate.SharedKeys.v09587, maskMove29), (EN.Certificate.SharedKeys.v09589, maskMove13), (EN.Certificate.SharedKeys.v09740, maskMove14), (EN.Certificate.SharedKeys.v09797, maskMove23), (EN.Certificate.SharedKeys.v10024, maskMove24), (EN.Certificate.SharedKeys.v10025, maskMove15), (EN.Certificate.SharedKeys.v10212, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (965453) 16777216, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04960, maskMove32), (EN.Certificate.SharedKeys.v16247, maskMove33), (EN.Certificate.SharedKeys.v16901, maskMove34), (EN.Certificate.SharedKeys.v17020, maskMove35), (EN.Certificate.SharedKeys.v18443, maskMove36), (EN.Certificate.SharedKeys.v17995, maskMove37), (EN.Certificate.SharedKeys.v18447, maskMove38), (EN.Certificate.SharedKeys.v21907, maskMove39), (EN.Certificate.SharedKeys.v22534, maskMove40), (EN.Certificate.SharedKeys.v18203, maskMove41), (EN.Certificate.SharedKeys.v22158, maskMove42), (EN.Certificate.SharedKeys.v19031, maskMove43), (EN.Certificate.SharedKeys.v22725, maskMove44), (EN.Certificate.SharedKeys.v25623, maskMove45), (EN.Certificate.SharedKeys.v25751, maskMove46), (EN.Certificate.SharedKeys.v25998, maskMove47), (EN.Certificate.SharedKeys.v26559, maskMove48), (EN.Certificate.SharedKeys.v22035, maskMove49), (EN.Certificate.SharedKeys.v22161, maskMove50), (EN.Certificate.SharedKeys.v24694, maskMove51), (EN.Certificate.SharedKeys.v25757, maskMove52), (EN.Certificate.SharedKeys.v22661, maskMove53), (EN.Certificate.SharedKeys.v22728, maskMove54), (EN.Certificate.SharedKeys.v26511, maskMove55), (EN.Certificate.SharedKeys.v26566, maskMove56), (EN.Certificate.SharedKeys.v27409, maskMove57), (EN.Certificate.SharedKeys.v27438, maskMove58), (EN.Certificate.SharedKeys.v27498, maskMove59), (EN.Certificate.SharedKeys.v27598, maskMove60), (EN.Certificate.SharedKeys.v27546, maskMove61), (EN.Certificate.SharedKeys.v27601, maskMove62), (EN.Certificate.SharedKeys.v27678, maskMove63), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-616371) 67108864, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04959, maskMove32), (EN.Certificate.SharedKeys.v16251, maskMove65), (EN.Certificate.SharedKeys.v16901, maskMove34), (EN.Certificate.SharedKeys.v18005, maskMove66), (EN.Certificate.SharedKeys.v18443, maskMove36), (EN.Certificate.SharedKeys.v17022, maskMove67), (EN.Certificate.SharedKeys.v18447, maskMove38), (EN.Certificate.SharedKeys.v21912, maskMove68), (EN.Certificate.SharedKeys.v22534, maskMove40), (EN.Certificate.SharedKeys.v22032, maskMove69), (EN.Certificate.SharedKeys.v22158, maskMove42), (EN.Certificate.SharedKeys.v22659, maskMove70), (EN.Certificate.SharedKeys.v22725, maskMove44), (EN.Certificate.SharedKeys.v24685, maskMove71), (EN.Certificate.SharedKeys.v25751, maskMove46), (EN.Certificate.SharedKeys.v26504, maskMove72), (EN.Certificate.SharedKeys.v26559, maskMove48), (EN.Certificate.SharedKeys.v18208, maskMove73), (EN.Certificate.SharedKeys.v22161, maskMove50), (EN.Certificate.SharedKeys.v25629, maskMove74), (EN.Certificate.SharedKeys.v25757, maskMove52), (EN.Certificate.SharedKeys.v19034, maskMove75), (EN.Certificate.SharedKeys.v22728, maskMove54), (EN.Certificate.SharedKeys.v26003, maskMove76), (EN.Certificate.SharedKeys.v26566, maskMove56), (EN.Certificate.SharedKeys.v27412, maskMove77), (EN.Certificate.SharedKeys.v27438, maskMove58), (EN.Certificate.SharedKeys.v27543, maskMove78), (EN.Certificate.SharedKeys.v27598, maskMove60), (EN.Certificate.SharedKeys.v27501, maskMove79), (EN.Certificate.SharedKeys.v27601, maskMove62), (EN.Certificate.SharedKeys.v27681, maskMove80), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (477177) 67108864, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04958, maskMove32), (EN.Certificate.SharedKeys.v16690, maskMove81), (EN.Certificate.SharedKeys.v17020, maskMove35), (EN.Certificate.SharedKeys.v18005, maskMove66), (EN.Certificate.SharedKeys.v18443, maskMove36), (EN.Certificate.SharedKeys.v21788, maskMove82), (EN.Certificate.SharedKeys.v21907, maskMove39), (EN.Certificate.SharedKeys.v21912, maskMove68), (EN.Certificate.SharedKeys.v22534, maskMove40), (EN.Certificate.SharedKeys.v18924, maskMove83), (EN.Certificate.SharedKeys.v19031, maskMove43), (EN.Certificate.SharedKeys.v22659, maskMove70), (EN.Certificate.SharedKeys.v22725, maskMove44), (EN.Certificate.SharedKeys.v25963, maskMove84), (EN.Certificate.SharedKeys.v25998, maskMove47), (EN.Certificate.SharedKeys.v26504, maskMove72), (EN.Certificate.SharedKeys.v26559, maskMove48), (EN.Certificate.SharedKeys.v24478, maskMove85), (EN.Certificate.SharedKeys.v24694, maskMove51), (EN.Certificate.SharedKeys.v25629, maskMove74), (EN.Certificate.SharedKeys.v25757, maskMove52), (EN.Certificate.SharedKeys.v25966, maskMove86), (EN.Certificate.SharedKeys.v26511, maskMove55), (EN.Certificate.SharedKeys.v26003, maskMove76), (EN.Certificate.SharedKeys.v26566, maskMove56), (EN.Certificate.SharedKeys.v27463, maskMove87), (EN.Certificate.SharedKeys.v27498, maskMove59), (EN.Certificate.SharedKeys.v27543, maskMove78), (EN.Certificate.SharedKeys.v27598, maskMove60), (EN.Certificate.SharedKeys.v27629, maskMove88), (EN.Certificate.SharedKeys.v27678, maskMove63), (EN.Certificate.SharedKeys.v27681, maskMove80), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1930795) 33554432, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04957, maskMove32), (EN.Certificate.SharedKeys.v16677, maskMove89), (EN.Certificate.SharedKeys.v17995, maskMove37), (EN.Certificate.SharedKeys.v17022, maskMove67), (EN.Certificate.SharedKeys.v18447, maskMove38), (EN.Certificate.SharedKeys.v21788, maskMove82), (EN.Certificate.SharedKeys.v21907, maskMove39), (EN.Certificate.SharedKeys.v21912, maskMove68), (EN.Certificate.SharedKeys.v22534, maskMove40), (EN.Certificate.SharedKeys.v24464, maskMove90), (EN.Certificate.SharedKeys.v25623, maskMove45), (EN.Certificate.SharedKeys.v24685, maskMove71), (EN.Certificate.SharedKeys.v25751, maskMove46), (EN.Certificate.SharedKeys.v25963, maskMove84), (EN.Certificate.SharedKeys.v25998, maskMove47), (EN.Certificate.SharedKeys.v26504, maskMove72), (EN.Certificate.SharedKeys.v26559, maskMove48), (EN.Certificate.SharedKeys.v18926, maskMove91), (EN.Certificate.SharedKeys.v22661, maskMove53), (EN.Certificate.SharedKeys.v19034, maskMove75), (EN.Certificate.SharedKeys.v22728, maskMove54), (EN.Certificate.SharedKeys.v25966, maskMove86), (EN.Certificate.SharedKeys.v26511, maskMove55), (EN.Certificate.SharedKeys.v26003, maskMove76), (EN.Certificate.SharedKeys.v26566, maskMove56), (EN.Certificate.SharedKeys.v27451, maskMove92), (EN.Certificate.SharedKeys.v27546, maskMove61), (EN.Certificate.SharedKeys.v27501, maskMove79), (EN.Certificate.SharedKeys.v27601, maskMove62), (EN.Certificate.SharedKeys.v27629, maskMove88), (EN.Certificate.SharedKeys.v27678, maskMove63), (EN.Certificate.SharedKeys.v27681, maskMove80), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1103381) 33554432, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04956, maskMove32), (EN.Certificate.SharedKeys.v17965, maskMove93), (EN.Certificate.SharedKeys.v18203, maskMove41), (EN.Certificate.SharedKeys.v22032, maskMove69), (EN.Certificate.SharedKeys.v22158, maskMove42), (EN.Certificate.SharedKeys.v18924, maskMove83), (EN.Certificate.SharedKeys.v19031, maskMove43), (EN.Certificate.SharedKeys.v22659, maskMove70), (EN.Certificate.SharedKeys.v22725, maskMove44), (EN.Certificate.SharedKeys.v24464, maskMove90), (EN.Certificate.SharedKeys.v25623, maskMove45), (EN.Certificate.SharedKeys.v24685, maskMove71), (EN.Certificate.SharedKeys.v25751, maskMove46), (EN.Certificate.SharedKeys.v25963, maskMove84), (EN.Certificate.SharedKeys.v25998, maskMove47), (EN.Certificate.SharedKeys.v26504, maskMove72), (EN.Certificate.SharedKeys.v26559, maskMove48), (EN.Certificate.SharedKeys.v27396, maskMove94), (EN.Certificate.SharedKeys.v27409, maskMove57), (EN.Certificate.SharedKeys.v27412, maskMove77), (EN.Certificate.SharedKeys.v27438, maskMove58), (EN.Certificate.SharedKeys.v27463, maskMove87), (EN.Certificate.SharedKeys.v27498, maskMove59), (EN.Certificate.SharedKeys.v27543, maskMove78), (EN.Certificate.SharedKeys.v27598, maskMove60), (EN.Certificate.SharedKeys.v27451, maskMove92), (EN.Certificate.SharedKeys.v27546, maskMove61), (EN.Certificate.SharedKeys.v27501, maskMove79), (EN.Certificate.SharedKeys.v27601, maskMove62), (EN.Certificate.SharedKeys.v27629, maskMove88), (EN.Certificate.SharedKeys.v27678, maskMove63), (EN.Certificate.SharedKeys.v27681, maskMove80), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (187233) 67108864, #[(⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04955, maskMove32), (EN.Certificate.SharedKeys.v17971, maskMove95), (EN.Certificate.SharedKeys.v22035, maskMove49), (EN.Certificate.SharedKeys.v18208, maskMove73), (EN.Certificate.SharedKeys.v22161, maskMove50), (EN.Certificate.SharedKeys.v24478, maskMove85), (EN.Certificate.SharedKeys.v24694, maskMove51), (EN.Certificate.SharedKeys.v25629, maskMove74), (EN.Certificate.SharedKeys.v25757, maskMove52), (EN.Certificate.SharedKeys.v18926, maskMove91), (EN.Certificate.SharedKeys.v22661, maskMove53), (EN.Certificate.SharedKeys.v19034, maskMove75), (EN.Certificate.SharedKeys.v22728, maskMove54), (EN.Certificate.SharedKeys.v25966, maskMove86), (EN.Certificate.SharedKeys.v26511, maskMove55), (EN.Certificate.SharedKeys.v26003, maskMove76), (EN.Certificate.SharedKeys.v26566, maskMove56), (EN.Certificate.SharedKeys.v27396, maskMove94), (EN.Certificate.SharedKeys.v27409, maskMove57), (EN.Certificate.SharedKeys.v27412, maskMove77), (EN.Certificate.SharedKeys.v27438, maskMove58), (EN.Certificate.SharedKeys.v27463, maskMove87), (EN.Certificate.SharedKeys.v27498, maskMove59), (EN.Certificate.SharedKeys.v27543, maskMove78), (EN.Certificate.SharedKeys.v27598, maskMove60), (EN.Certificate.SharedKeys.v27451, maskMove92), (EN.Certificate.SharedKeys.v27546, maskMove61), (EN.Certificate.SharedKeys.v27501, maskMove79), (EN.Certificate.SharedKeys.v27601, maskMove62), (EN.Certificate.SharedKeys.v27629, maskMove88), (EN.Certificate.SharedKeys.v27678, maskMove63), (EN.Certificate.SharedKeys.v27681, maskMove80), (EN.Certificate.SharedKeys.v27720, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (3199839) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00053, maskMove96), (EN.Certificate.SharedKeys.v00191, maskMove97), (EN.Certificate.SharedKeys.v00339, maskMove98), (EN.Certificate.SharedKeys.v00493, maskMove99), (EN.Certificate.SharedKeys.v00614, maskMove100)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (3199839) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-9664979) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -2), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00060, maskMove101), (EN.Certificate.SharedKeys.v00147, maskMove102), (EN.Certificate.SharedKeys.v00339, maskMove98), (EN.Certificate.SharedKeys.v00339, maskMove103), (EN.Certificate.SharedKeys.v00614, maskMove100)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (285075) 8388608, #[(⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00186, maskMove104), (EN.Certificate.SharedKeys.v01047, maskMove105), (EN.Certificate.SharedKeys.v01871, maskMove106), (EN.Certificate.SharedKeys.v01341, maskMove107), (EN.Certificate.SharedKeys.v02111, maskMove108), (EN.Certificate.SharedKeys.v02531, maskMove109), (EN.Certificate.SharedKeys.v02648, maskMove110), (EN.Certificate.SharedKeys.v02703, maskMove111), (EN.Certificate.SharedKeys.v03038, maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (407019) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00188, maskMove104), (EN.Certificate.SharedKeys.v01029, maskMove113), (EN.Certificate.SharedKeys.v01320, maskMove114), (EN.Certificate.SharedKeys.v01852, maskMove115), (EN.Certificate.SharedKeys.v02069, maskMove116), (EN.Certificate.SharedKeys.v02531, maskMove109), (EN.Certificate.SharedKeys.v02648, maskMove110), (EN.Certificate.SharedKeys.v02703, maskMove111), (EN.Certificate.SharedKeys.v03038, maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-49465) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00194, maskMove104), (EN.Certificate.SharedKeys.v00791, maskMove117), (EN.Certificate.SharedKeys.v01145, maskMove118), (EN.Certificate.SharedKeys.v01852, maskMove115), (EN.Certificate.SharedKeys.v02069, maskMove116), (EN.Certificate.SharedKeys.v01341, maskMove107), (EN.Certificate.SharedKeys.v02111, maskMove108), (EN.Certificate.SharedKeys.v02703, maskMove111), (EN.Certificate.SharedKeys.v03038, maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04592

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
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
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
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-508849) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00204, maskMove0), (EN.Certificate.SharedKeys.v00773, maskMove1), (EN.Certificate.SharedKeys.v01145, maskMove2), (EN.Certificate.SharedKeys.v01320, maskMove3), (EN.Certificate.SharedKeys.v02069, maskMove4), (EN.Certificate.SharedKeys.v01871, maskMove5), (EN.Certificate.SharedKeys.v02111, maskMove6), (EN.Certificate.SharedKeys.v02648, maskMove7), (EN.Certificate.SharedKeys.v03038, maskMove8)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-579867) 16777216, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01020, maskMove9), (EN.Certificate.SharedKeys.v04967, maskMove10), (EN.Certificate.SharedKeys.v06041, maskMove11), (EN.Certificate.SharedKeys.v05475, maskMove12), (EN.Certificate.SharedKeys.v06371, maskMove13), (EN.Certificate.SharedKeys.v07055, maskMove14), (EN.Certificate.SharedKeys.v08625, maskMove15), (EN.Certificate.SharedKeys.v08329, maskMove16), (EN.Certificate.SharedKeys.v08896, maskMove17), (EN.Certificate.SharedKeys.v09497, maskMove18), (EN.Certificate.SharedKeys.v09542, maskMove19), (EN.Certificate.SharedKeys.v09609, maskMove20), (EN.Certificate.SharedKeys.v09714, maskMove21), (EN.Certificate.SharedKeys.v09789, maskMove22), (EN.Certificate.SharedKeys.v09989, maskMove23), (EN.Certificate.SharedKeys.v10039, maskMove24), (EN.Certificate.SharedKeys.v10186, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-26889) 33554432, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01029, maskMove9), (EN.Certificate.SharedKeys.v03957, maskMove26), (EN.Certificate.SharedKeys.v04223, maskMove27), (EN.Certificate.SharedKeys.v05180, maskMove28), (EN.Certificate.SharedKeys.v05835, maskMove29), (EN.Certificate.SharedKeys.v05975, maskMove30), (EN.Certificate.SharedKeys.v06264, maskMove31), (EN.Certificate.SharedKeys.v08545, maskMove32), (EN.Certificate.SharedKeys.v08720, maskMove33), (EN.Certificate.SharedKeys.v05475, maskMove12), (EN.Certificate.SharedKeys.v06371, maskMove13), (EN.Certificate.SharedKeys.v08329, maskMove16), (EN.Certificate.SharedKeys.v08896, maskMove17), (EN.Certificate.SharedKeys.v09609, maskMove20), (EN.Certificate.SharedKeys.v09714, maskMove21), (EN.Certificate.SharedKeys.v10039, maskMove24), (EN.Certificate.SharedKeys.v10186, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1364717) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01025, maskMove9), (EN.Certificate.SharedKeys.v04715, maskMove34), (EN.Certificate.SharedKeys.v05081, maskMove35), (EN.Certificate.SharedKeys.v05180, maskMove28), (EN.Certificate.SharedKeys.v05835, maskMove29), (EN.Certificate.SharedKeys.v07033, maskMove36), (EN.Certificate.SharedKeys.v08240, maskMove37), (EN.Certificate.SharedKeys.v08545, maskMove32), (EN.Certificate.SharedKeys.v08720, maskMove33), (EN.Certificate.SharedKeys.v07055, maskMove14), (EN.Certificate.SharedKeys.v08625, maskMove15), (EN.Certificate.SharedKeys.v08329, maskMove16), (EN.Certificate.SharedKeys.v08896, maskMove17), (EN.Certificate.SharedKeys.v09789, maskMove22), (EN.Certificate.SharedKeys.v09989, maskMove23), (EN.Certificate.SharedKeys.v10039, maskMove24), (EN.Certificate.SharedKeys.v10186, maskMove25)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2292665) 33554432, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01034, maskMove9), (EN.Certificate.SharedKeys.v03905, maskMove38), (EN.Certificate.SharedKeys.v04223, maskMove27), (EN.Certificate.SharedKeys.v05081, maskMove35), (EN.Certificate.SharedKeys.v05835, maskMove29), (EN.Certificate.SharedKeys.v05422, maskMove39), (EN.Certificate.SharedKeys.v06264, maskMove31), (EN.Certificate.SharedKeys.v08240, maskMove37), (EN.Certificate.SharedKeys.v08720, maskMove33), (EN.Certificate.SharedKeys.v06041, maskMove11), (EN.Certificate.SharedKeys.v06371, maskMove13), (EN.Certificate.SharedKeys.v08625, maskMove15), (EN.Certificate.SharedKeys.v08896, maskMove17), (EN.Certificate.SharedKeys.v09542, maskMove19), (EN.Certificate.SharedKeys.v09714, maskMove21), (EN.Certificate.SharedKeys.v09989, maskMove23), (EN.Certificate.SharedKeys.v10186, maskMove25)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (4435411) 67108864, #[(⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01022, maskMove9), (EN.Certificate.SharedKeys.v04944, maskMove40), (EN.Certificate.SharedKeys.v05422, maskMove39), (EN.Certificate.SharedKeys.v05975, maskMove30), (EN.Certificate.SharedKeys.v06264, maskMove31), (EN.Certificate.SharedKeys.v07033, maskMove36), (EN.Certificate.SharedKeys.v08240, maskMove37), (EN.Certificate.SharedKeys.v08545, maskMove32), (EN.Certificate.SharedKeys.v08720, maskMove33), (EN.Certificate.SharedKeys.v09497, maskMove18), (EN.Certificate.SharedKeys.v09542, maskMove19), (EN.Certificate.SharedKeys.v09609, maskMove20), (EN.Certificate.SharedKeys.v09714, maskMove21), (EN.Certificate.SharedKeys.v09789, maskMove22), (EN.Certificate.SharedKeys.v09989, maskMove23), (EN.Certificate.SharedKeys.v10039, maskMove24), (EN.Certificate.SharedKeys.v10186, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-88911) 4194304, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00191, maskMove0), (EN.Certificate.SharedKeys.v00790, maskMove41), (EN.Certificate.SharedKeys.v01142, maskMove2), (EN.Certificate.SharedKeys.v01849, maskMove42), (EN.Certificate.SharedKeys.v02066, maskMove4), (EN.Certificate.SharedKeys.v01340, maskMove43), (EN.Certificate.SharedKeys.v02110, maskMove6), (EN.Certificate.SharedKeys.v02702, maskMove44), (EN.Certificate.SharedKeys.v03035, maskMove8)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-846751) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00182, maskMove0), (EN.Certificate.SharedKeys.v01046, maskMove45), (EN.Certificate.SharedKeys.v01870, maskMove5), (EN.Certificate.SharedKeys.v01340, maskMove43), (EN.Certificate.SharedKeys.v02110, maskMove6), (EN.Certificate.SharedKeys.v02527, maskMove46), (EN.Certificate.SharedKeys.v02642, maskMove7), (EN.Certificate.SharedKeys.v02702, maskMove44), (EN.Certificate.SharedKeys.v03035, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (2153603) 16777216, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00201, maskMove0), (EN.Certificate.SharedKeys.v00768, maskMove1), (EN.Certificate.SharedKeys.v01142, maskMove2), (EN.Certificate.SharedKeys.v01310, maskMove3), (EN.Certificate.SharedKeys.v02066, maskMove4), (EN.Certificate.SharedKeys.v01870, maskMove5), (EN.Certificate.SharedKeys.v02110, maskMove6), (EN.Certificate.SharedKeys.v02642, maskMove7), (EN.Certificate.SharedKeys.v03035, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2239817) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00185, maskMove0), (EN.Certificate.SharedKeys.v01019, maskMove47), (EN.Certificate.SharedKeys.v01310, maskMove3), (EN.Certificate.SharedKeys.v01849, maskMove42), (EN.Certificate.SharedKeys.v02066, maskMove4), (EN.Certificate.SharedKeys.v02527, maskMove46), (EN.Certificate.SharedKeys.v02642, maskMove7), (EN.Certificate.SharedKeys.v02702, maskMove44), (EN.Certificate.SharedKeys.v03035, maskMove8)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-383649) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01047, maskMove9), (EN.Certificate.SharedKeys.v03912, maskMove26), (EN.Certificate.SharedKeys.v04230, maskMove27), (EN.Certificate.SharedKeys.v05089, maskMove28), (EN.Certificate.SharedKeys.v05842, maskMove29), (EN.Certificate.SharedKeys.v05988, maskMove30), (EN.Certificate.SharedKeys.v06285, maskMove31), (EN.Certificate.SharedKeys.v08557, maskMove32), (EN.Certificate.SharedKeys.v08748, maskMove33), (EN.Certificate.SharedKeys.v05447, maskMove48), (EN.Certificate.SharedKeys.v06287, maskMove13), (EN.Certificate.SharedKeys.v08257, maskMove16), (EN.Certificate.SharedKeys.v08749, maskMove17), (EN.Certificate.SharedKeys.v09570, maskMove49), (EN.Certificate.SharedKeys.v09721, maskMove21), (EN.Certificate.SharedKeys.v09997, maskMove24), (EN.Certificate.SharedKeys.v10193, maskMove25)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3391943) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01041, maskMove9), (EN.Certificate.SharedKeys.v04966, maskMove50), (EN.Certificate.SharedKeys.v05990, maskMove51), (EN.Certificate.SharedKeys.v05447, maskMove48), (EN.Certificate.SharedKeys.v06287, maskMove13), (EN.Certificate.SharedKeys.v07022, maskMove14), (EN.Certificate.SharedKeys.v08558, maskMove15), (EN.Certificate.SharedKeys.v08257, maskMove16), (EN.Certificate.SharedKeys.v08749, maskMove17), (EN.Certificate.SharedKeys.v09499, maskMove52), (EN.Certificate.SharedKeys.v09568, maskMove19), (EN.Certificate.SharedKeys.v09570, maskMove49), (EN.Certificate.SharedKeys.v09721, maskMove21), (EN.Certificate.SharedKeys.v09768, maskMove22), (EN.Certificate.SharedKeys.v09996, maskMove23), (EN.Certificate.SharedKeys.v09997, maskMove24), (EN.Certificate.SharedKeys.v10193, maskMove25)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3070791) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01048, maskMove53), (EN.Certificate.SharedKeys.v03911, maskMove54), (EN.Certificate.SharedKeys.v04230, maskMove27), (EN.Certificate.SharedKeys.v05088, maskMove35), (EN.Certificate.SharedKeys.v05842, maskMove29), (EN.Certificate.SharedKeys.v05443, maskMove39), (EN.Certificate.SharedKeys.v06285, maskMove31), (EN.Certificate.SharedKeys.v08254, maskMove37), (EN.Certificate.SharedKeys.v08748, maskMove33), (EN.Certificate.SharedKeys.v05990, maskMove51), (EN.Certificate.SharedKeys.v06287, maskMove13), (EN.Certificate.SharedKeys.v08558, maskMove15), (EN.Certificate.SharedKeys.v08749, maskMove17), (EN.Certificate.SharedKeys.v09568, maskMove19), (EN.Certificate.SharedKeys.v09721, maskMove21), (EN.Certificate.SharedKeys.v09996, maskMove23), (EN.Certificate.SharedKeys.v10193, maskMove25)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-338207) 16777216, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01044, maskMove9), (EN.Certificate.SharedKeys.v04703, maskMove34), (EN.Certificate.SharedKeys.v05088, maskMove35), (EN.Certificate.SharedKeys.v05089, maskMove28), (EN.Certificate.SharedKeys.v05842, maskMove29), (EN.Certificate.SharedKeys.v07020, maskMove36), (EN.Certificate.SharedKeys.v08254, maskMove37), (EN.Certificate.SharedKeys.v08557, maskMove32), (EN.Certificate.SharedKeys.v08748, maskMove33), (EN.Certificate.SharedKeys.v07022, maskMove14), (EN.Certificate.SharedKeys.v08558, maskMove15), (EN.Certificate.SharedKeys.v08257, maskMove16), (EN.Certificate.SharedKeys.v08749, maskMove17), (EN.Certificate.SharedKeys.v09768, maskMove22), (EN.Certificate.SharedKeys.v09996, maskMove23), (EN.Certificate.SharedKeys.v09997, maskMove24), (EN.Certificate.SharedKeys.v10193, maskMove25)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-32297) 8388608, #[(⟨5, 58, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01042, maskMove53), (EN.Certificate.SharedKeys.v04962, maskMove40), (EN.Certificate.SharedKeys.v05443, maskMove39), (EN.Certificate.SharedKeys.v05988, maskMove30), (EN.Certificate.SharedKeys.v06285, maskMove31), (EN.Certificate.SharedKeys.v07020, maskMove36), (EN.Certificate.SharedKeys.v08254, maskMove37), (EN.Certificate.SharedKeys.v08557, maskMove32), (EN.Certificate.SharedKeys.v08748, maskMove33), (EN.Certificate.SharedKeys.v09499, maskMove52), (EN.Certificate.SharedKeys.v09568, maskMove19), (EN.Certificate.SharedKeys.v09570, maskMove49), (EN.Certificate.SharedKeys.v09721, maskMove21), (EN.Certificate.SharedKeys.v09768, maskMove22), (EN.Certificate.SharedKeys.v09996, maskMove23), (EN.Certificate.SharedKeys.v09997, maskMove24), (EN.Certificate.SharedKeys.v10193, maskMove25)]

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
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (44453) 1048576, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04967, maskMove55), (EN.Certificate.SharedKeys.v16248, maskMove56), (EN.Certificate.SharedKeys.v16902, maskMove57), (EN.Certificate.SharedKeys.v17018, maskMove58), (EN.Certificate.SharedKeys.v18445, maskMove59), (EN.Certificate.SharedKeys.v17996, maskMove60), (EN.Certificate.SharedKeys.v18456, maskMove61), (EN.Certificate.SharedKeys.v21908, maskMove62), (EN.Certificate.SharedKeys.v22537, maskMove63), (EN.Certificate.SharedKeys.v18206, maskMove64), (EN.Certificate.SharedKeys.v22156, maskMove65), (EN.Certificate.SharedKeys.v19029, maskMove66), (EN.Certificate.SharedKeys.v22722, maskMove67), (EN.Certificate.SharedKeys.v25626, maskMove68), (EN.Certificate.SharedKeys.v25754, maskMove69), (EN.Certificate.SharedKeys.v25997, maskMove70), (EN.Certificate.SharedKeys.v26560, maskMove71), (EN.Certificate.SharedKeys.v22040, maskMove72), (EN.Certificate.SharedKeys.v22167, maskMove73), (EN.Certificate.SharedKeys.v24693, maskMove74), (EN.Certificate.SharedKeys.v25772, maskMove75), (EN.Certificate.SharedKeys.v22667, maskMove76), (EN.Certificate.SharedKeys.v22740, maskMove77), (EN.Certificate.SharedKeys.v26538, maskMove78), (EN.Certificate.SharedKeys.v26593, maskMove79), (EN.Certificate.SharedKeys.v27408, maskMove80), (EN.Certificate.SharedKeys.v27439, maskMove81), (EN.Certificate.SharedKeys.v27499, maskMove82), (EN.Certificate.SharedKeys.v27599, maskMove83), (EN.Certificate.SharedKeys.v27551, maskMove84), (EN.Certificate.SharedKeys.v27606, maskMove85), (EN.Certificate.SharedKeys.v27679, maskMove86), (EN.Certificate.SharedKeys.v27721, maskMove87)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04592
end
