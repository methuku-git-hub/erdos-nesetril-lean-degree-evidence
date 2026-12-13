module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import ENReplay.Keys.P007
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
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
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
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
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-340623) 33554432, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04729, maskMove0), (EN.Certificate.SharedKeys.v16684, maskMove1), (EN.Certificate.SharedKeys.v16784, maskMove2), (EN.Certificate.SharedKeys.v17985, maskMove3), (EN.Certificate.SharedKeys.v18104, maskMove4), (EN.Certificate.SharedKeys.v21632, maskMove5), (EN.Certificate.SharedKeys.v21656, maskMove6), (EN.Certificate.SharedKeys.v21813, maskMove7), (EN.Certificate.SharedKeys.v21882, maskMove8), (EN.Certificate.SharedKeys.v18207, maskMove9), (EN.Certificate.SharedKeys.v18289, maskMove10), (EN.Certificate.SharedKeys.v22160, maskMove11), (EN.Certificate.SharedKeys.v22250, maskMove12), (EN.Certificate.SharedKeys.v22160, maskMove13), (EN.Certificate.SharedKeys.v22250, maskMove14), (EN.Certificate.SharedKeys.v24221, maskMove15), (EN.Certificate.SharedKeys.v24252, maskMove16), (EN.Certificate.SharedKeys.v24467, maskMove17), (EN.Certificate.SharedKeys.v24501, maskMove18), (EN.Certificate.SharedKeys.v24641, maskMove19), (EN.Certificate.SharedKeys.v24668, maskMove20), (EN.Certificate.SharedKeys.v24705, maskMove21), (EN.Certificate.SharedKeys.v24750, maskMove22), (EN.Certificate.SharedKeys.v24795, maskMove23), (EN.Certificate.SharedKeys.v24850, maskMove24), (EN.Certificate.SharedKeys.v24864, maskMove25), (EN.Certificate.SharedKeys.v24881, maskMove26), (EN.Certificate.SharedKeys.v24925, maskMove27), (EN.Certificate.SharedKeys.v24980, maskMove28), (EN.Certificate.SharedKeys.v24925, maskMove29), (EN.Certificate.SharedKeys.v24980, maskMove30), (EN.Certificate.SharedKeys.v25013, maskMove31), (EN.Certificate.SharedKeys.v25051, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-340623) 33554432, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04729, maskMove0), (EN.Certificate.SharedKeys.v16684, maskMove1), (EN.Certificate.SharedKeys.v16784, maskMove2), (EN.Certificate.SharedKeys.v17985, maskMove3), (EN.Certificate.SharedKeys.v18104, maskMove4), (EN.Certificate.SharedKeys.v21632, maskMove5), (EN.Certificate.SharedKeys.v21656, maskMove6), (EN.Certificate.SharedKeys.v21813, maskMove7), (EN.Certificate.SharedKeys.v21882, maskMove8), (EN.Certificate.SharedKeys.v18207, maskMove9), (EN.Certificate.SharedKeys.v18289, maskMove10), (EN.Certificate.SharedKeys.v22160, maskMove11), (EN.Certificate.SharedKeys.v22250, maskMove12), (EN.Certificate.SharedKeys.v22160, maskMove13), (EN.Certificate.SharedKeys.v22250, maskMove14), (EN.Certificate.SharedKeys.v24221, maskMove15), (EN.Certificate.SharedKeys.v24252, maskMove16), (EN.Certificate.SharedKeys.v24467, maskMove17), (EN.Certificate.SharedKeys.v24501, maskMove18), (EN.Certificate.SharedKeys.v24641, maskMove19), (EN.Certificate.SharedKeys.v24668, maskMove20), (EN.Certificate.SharedKeys.v24705, maskMove21), (EN.Certificate.SharedKeys.v24750, maskMove22), (EN.Certificate.SharedKeys.v24795, maskMove23), (EN.Certificate.SharedKeys.v24850, maskMove24), (EN.Certificate.SharedKeys.v24864, maskMove25), (EN.Certificate.SharedKeys.v24881, maskMove26), (EN.Certificate.SharedKeys.v24925, maskMove27), (EN.Certificate.SharedKeys.v24980, maskMove28), (EN.Certificate.SharedKeys.v24925, maskMove29), (EN.Certificate.SharedKeys.v24980, maskMove30), (EN.Certificate.SharedKeys.v25013, maskMove31), (EN.Certificate.SharedKeys.v25051, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6110535) 67108864, #[(⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04728, maskMove0), (EN.Certificate.SharedKeys.v17918, maskMove33), (EN.Certificate.SharedKeys.v21762, maskMove34), (EN.Certificate.SharedKeys.v18080, maskMove35), (EN.Certificate.SharedKeys.v21855, maskMove36), (EN.Certificate.SharedKeys.v18080, maskMove37), (EN.Certificate.SharedKeys.v21855, maskMove38), (EN.Certificate.SharedKeys.v18840, maskMove39), (EN.Certificate.SharedKeys.v22498, maskMove40), (EN.Certificate.SharedKeys.v24467, maskMove17), (EN.Certificate.SharedKeys.v24501, maskMove18), (EN.Certificate.SharedKeys.v24641, maskMove19), (EN.Certificate.SharedKeys.v24668, maskMove20), (EN.Certificate.SharedKeys.v24705, maskMove21), (EN.Certificate.SharedKeys.v24750, maskMove22), (EN.Certificate.SharedKeys.v24795, maskMove23), (EN.Certificate.SharedKeys.v24850, maskMove24), (EN.Certificate.SharedKeys.v24467, maskMove41), (EN.Certificate.SharedKeys.v24501, maskMove42), (EN.Certificate.SharedKeys.v24705, maskMove43), (EN.Certificate.SharedKeys.v24750, maskMove44), (EN.Certificate.SharedKeys.v24641, maskMove45), (EN.Certificate.SharedKeys.v24668, maskMove46), (EN.Certificate.SharedKeys.v24795, maskMove47), (EN.Certificate.SharedKeys.v24850, maskMove48), (EN.Certificate.SharedKeys.v24864, maskMove25), (EN.Certificate.SharedKeys.v24881, maskMove26), (EN.Certificate.SharedKeys.v24925, maskMove27), (EN.Certificate.SharedKeys.v24980, maskMove28), (EN.Certificate.SharedKeys.v24925, maskMove29), (EN.Certificate.SharedKeys.v24980, maskMove30), (EN.Certificate.SharedKeys.v25013, maskMove31), (EN.Certificate.SharedKeys.v25051, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4155515) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00262, maskMove49), (EN.Certificate.SharedKeys.v00854, maskMove50), (EN.Certificate.SharedKeys.v01266, maskMove51), (EN.Certificate.SharedKeys.v01927, maskMove52), (EN.Certificate.SharedKeys.v02191, maskMove53), (EN.Certificate.SharedKeys.v01403, maskMove54), (EN.Certificate.SharedKeys.v02196, maskMove55), (EN.Certificate.SharedKeys.v02766, maskMove56), (EN.Certificate.SharedKeys.v03080, maskMove57)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1684803) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00266, maskMove58), (EN.Certificate.SharedKeys.v00849, maskMove59), (EN.Certificate.SharedKeys.v01266, maskMove51), (EN.Certificate.SharedKeys.v01394, maskMove60), (EN.Certificate.SharedKeys.v02191, maskMove53), (EN.Certificate.SharedKeys.v01932, maskMove61), (EN.Certificate.SharedKeys.v02196, maskMove55), (EN.Certificate.SharedKeys.v02754, maskMove62), (EN.Certificate.SharedKeys.v03080, maskMove57)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (5716117) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00257, maskMove49), (EN.Certificate.SharedKeys.v01062, maskMove63), (EN.Certificate.SharedKeys.v01932, maskMove61), (EN.Certificate.SharedKeys.v01403, maskMove54), (EN.Certificate.SharedKeys.v02196, maskMove55), (EN.Certificate.SharedKeys.v02542, maskMove64), (EN.Certificate.SharedKeys.v02754, maskMove62), (EN.Certificate.SharedKeys.v02766, maskMove56), (EN.Certificate.SharedKeys.v03080, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-22613215) 33554432, #[(⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00259, maskMove49), (EN.Certificate.SharedKeys.v01058, maskMove65), (EN.Certificate.SharedKeys.v01394, maskMove60), (EN.Certificate.SharedKeys.v01927, maskMove52), (EN.Certificate.SharedKeys.v02191, maskMove53), (EN.Certificate.SharedKeys.v02542, maskMove64), (EN.Certificate.SharedKeys.v02754, maskMove62), (EN.Certificate.SharedKeys.v02766, maskMove56), (EN.Certificate.SharedKeys.v03080, maskMove57)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-446875) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00855, maskMove59), (EN.Certificate.SharedKeys.v03824, maskMove66), (EN.Certificate.SharedKeys.v04044, maskMove67), (EN.Certificate.SharedKeys.v04110, maskMove68), (EN.Certificate.SharedKeys.v04614, maskMove69), (EN.Certificate.SharedKeys.v04803, maskMove70), (EN.Certificate.SharedKeys.v05326, maskMove71), (EN.Certificate.SharedKeys.v05610, maskMove72), (EN.Certificate.SharedKeys.v06544, maskMove73), (EN.Certificate.SharedKeys.v04825, maskMove74), (EN.Certificate.SharedKeys.v05356, maskMove75), (EN.Certificate.SharedKeys.v05639, maskMove76), (EN.Certificate.SharedKeys.v06580, maskMove77), (EN.Certificate.SharedKeys.v07183, maskMove78), (EN.Certificate.SharedKeys.v07553, maskMove79), (EN.Certificate.SharedKeys.v07701, maskMove80), (EN.Certificate.SharedKeys.v08055, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-313159) 16777216, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00850, maskMove59), (EN.Certificate.SharedKeys.v03894, maskMove82), (EN.Certificate.SharedKeys.v04044, maskMove67), (EN.Certificate.SharedKeys.v04526, maskMove83), (EN.Certificate.SharedKeys.v04614, maskMove69), (EN.Certificate.SharedKeys.v05031, maskMove84), (EN.Certificate.SharedKeys.v05326, maskMove71), (EN.Certificate.SharedKeys.v06292, maskMove85), (EN.Certificate.SharedKeys.v06544, maskMove73), (EN.Certificate.SharedKeys.v05053, maskMove86), (EN.Certificate.SharedKeys.v05356, maskMove75), (EN.Certificate.SharedKeys.v06328, maskMove87), (EN.Certificate.SharedKeys.v06580, maskMove77), (EN.Certificate.SharedKeys.v07463, maskMove88), (EN.Certificate.SharedKeys.v07553, maskMove79), (EN.Certificate.SharedKeys.v07855, maskMove89), (EN.Certificate.SharedKeys.v08055, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1489799) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00841, maskMove59), (EN.Certificate.SharedKeys.v04736, maskMove90), (EN.Certificate.SharedKeys.v04825, maskMove74), (EN.Certificate.SharedKeys.v05053, maskMove86), (EN.Certificate.SharedKeys.v05356, maskMove75), (EN.Certificate.SharedKeys.v05462, maskMove91), (EN.Certificate.SharedKeys.v05639, maskMove76), (EN.Certificate.SharedKeys.v06328, maskMove87), (EN.Certificate.SharedKeys.v06580, maskMove77), (EN.Certificate.SharedKeys.v07065, maskMove92), (EN.Certificate.SharedKeys.v07183, maskMove78), (EN.Certificate.SharedKeys.v07463, maskMove88), (EN.Certificate.SharedKeys.v07553, maskMove79), (EN.Certificate.SharedKeys.v07617, maskMove93), (EN.Certificate.SharedKeys.v07701, maskMove80), (EN.Certificate.SharedKeys.v07855, maskMove89), (EN.Certificate.SharedKeys.v08055, maskMove81)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1529389) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00846, maskMove59), (EN.Certificate.SharedKeys.v03936, maskMove94), (EN.Certificate.SharedKeys.v04110, maskMove68), (EN.Certificate.SharedKeys.v04526, maskMove83), (EN.Certificate.SharedKeys.v04614, maskMove69), (EN.Certificate.SharedKeys.v05436, maskMove95), (EN.Certificate.SharedKeys.v05610, maskMove72), (EN.Certificate.SharedKeys.v06292, maskMove85), (EN.Certificate.SharedKeys.v06544, maskMove73), (EN.Certificate.SharedKeys.v05462, maskMove91), (EN.Certificate.SharedKeys.v05639, maskMove76), (EN.Certificate.SharedKeys.v06328, maskMove87), (EN.Certificate.SharedKeys.v06580, maskMove77), (EN.Certificate.SharedKeys.v07617, maskMove93), (EN.Certificate.SharedKeys.v07701, maskMove80), (EN.Certificate.SharedKeys.v07855, maskMove89), (EN.Certificate.SharedKeys.v08055, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-7315031) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00843, maskMove59), (EN.Certificate.SharedKeys.v04721, maskMove96), (EN.Certificate.SharedKeys.v04803, maskMove70), (EN.Certificate.SharedKeys.v05031, maskMove84), (EN.Certificate.SharedKeys.v05326, maskMove71), (EN.Certificate.SharedKeys.v05436, maskMove95), (EN.Certificate.SharedKeys.v05610, maskMove72), (EN.Certificate.SharedKeys.v06292, maskMove85), (EN.Certificate.SharedKeys.v06544, maskMove73), (EN.Certificate.SharedKeys.v07065, maskMove92), (EN.Certificate.SharedKeys.v07183, maskMove78), (EN.Certificate.SharedKeys.v07463, maskMove88), (EN.Certificate.SharedKeys.v07553, maskMove79), (EN.Certificate.SharedKeys.v07617, maskMove93), (EN.Certificate.SharedKeys.v07701, maskMove80), (EN.Certificate.SharedKeys.v07855, maskMove89), (EN.Certificate.SharedKeys.v08055, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-6790063) 67108864, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04738, maskMove97), (EN.Certificate.SharedKeys.v16183, maskMove98), (EN.Certificate.SharedKeys.v16714, maskMove99), (EN.Certificate.SharedKeys.v16715, maskMove100), (EN.Certificate.SharedKeys.v17956, maskMove101), (EN.Certificate.SharedKeys.v16786, maskMove2), (EN.Certificate.SharedKeys.v18106, maskMove4), (EN.Certificate.SharedKeys.v21657, maskMove6), (EN.Certificate.SharedKeys.v21884, maskMove8), (EN.Certificate.SharedKeys.v16785, maskMove102), (EN.Certificate.SharedKeys.v21659, maskMove103), (EN.Certificate.SharedKeys.v18108, maskMove104), (EN.Certificate.SharedKeys.v21887, maskMove105), (EN.Certificate.SharedKeys.v18291, maskMove106), (EN.Certificate.SharedKeys.v22255, maskMove12), (EN.Certificate.SharedKeys.v22252, maskMove14), (EN.Certificate.SharedKeys.v24255, maskMove16), (EN.Certificate.SharedKeys.v21760, maskMove34), (EN.Certificate.SharedKeys.v21841, maskMove36), (EN.Certificate.SharedKeys.v21850, maskMove38), (EN.Certificate.SharedKeys.v22495, maskMove40), (EN.Certificate.SharedKeys.v24505, maskMove18), (EN.Certificate.SharedKeys.v24670, maskMove20), (EN.Certificate.SharedKeys.v24751, maskMove22), (EN.Certificate.SharedKeys.v24851, maskMove24), (EN.Certificate.SharedKeys.v24504, maskMove42), (EN.Certificate.SharedKeys.v24752, maskMove44), (EN.Certificate.SharedKeys.v24671, maskMove46), (EN.Certificate.SharedKeys.v24852, maskMove48), (EN.Certificate.SharedKeys.v24883, maskMove107), (EN.Certificate.SharedKeys.v24981, maskMove28), (EN.Certificate.SharedKeys.v24982, maskMove30), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-953) 65536, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04737, maskMove97), (EN.Certificate.SharedKeys.v16222, maskMove108), (EN.Certificate.SharedKeys.v16714, maskMove99), (EN.Certificate.SharedKeys.v16873, maskMove109), (EN.Certificate.SharedKeys.v17956, maskMove101), (EN.Certificate.SharedKeys.v17986, maskMove3), (EN.Certificate.SharedKeys.v18106, maskMove4), (EN.Certificate.SharedKeys.v21814, maskMove7), (EN.Certificate.SharedKeys.v21884, maskMove8), (EN.Certificate.SharedKeys.v21634, maskMove110), (EN.Certificate.SharedKeys.v21659, maskMove103), (EN.Certificate.SharedKeys.v21817, maskMove111), (EN.Certificate.SharedKeys.v21887, maskMove105), (EN.Certificate.SharedKeys.v22165, maskMove11), (EN.Certificate.SharedKeys.v22255, maskMove12), (EN.Certificate.SharedKeys.v24224, maskMove15), (EN.Certificate.SharedKeys.v24255, maskMove16), (EN.Certificate.SharedKeys.v18071, maskMove35), (EN.Certificate.SharedKeys.v21841, maskMove36), (EN.Certificate.SharedKeys.v18839, maskMove39), (EN.Certificate.SharedKeys.v22495, maskMove40), (EN.Certificate.SharedKeys.v24643, maskMove19), (EN.Certificate.SharedKeys.v24670, maskMove20), (EN.Certificate.SharedKeys.v24796, maskMove23), (EN.Certificate.SharedKeys.v24851, maskMove24), (EN.Certificate.SharedKeys.v24707, maskMove43), (EN.Certificate.SharedKeys.v24752, maskMove44), (EN.Certificate.SharedKeys.v24797, maskMove47), (EN.Certificate.SharedKeys.v24852, maskMove48), (EN.Certificate.SharedKeys.v24926, maskMove27), (EN.Certificate.SharedKeys.v24981, maskMove28), (EN.Certificate.SharedKeys.v25014, maskMove31), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (401015) 16777216, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04736, maskMove97), (EN.Certificate.SharedKeys.v16228, maskMove112), (EN.Certificate.SharedKeys.v16715, maskMove100), (EN.Certificate.SharedKeys.v16873, maskMove109), (EN.Certificate.SharedKeys.v17956, maskMove101), (EN.Certificate.SharedKeys.v21633, maskMove5), (EN.Certificate.SharedKeys.v21657, maskMove6), (EN.Certificate.SharedKeys.v21814, maskMove7), (EN.Certificate.SharedKeys.v21884, maskMove8), (EN.Certificate.SharedKeys.v17988, maskMove113), (EN.Certificate.SharedKeys.v18108, maskMove104), (EN.Certificate.SharedKeys.v21817, maskMove111), (EN.Certificate.SharedKeys.v21887, maskMove105), (EN.Certificate.SharedKeys.v22162, maskMove13), (EN.Certificate.SharedKeys.v22252, maskMove14), (EN.Certificate.SharedKeys.v24224, maskMove15), (EN.Certificate.SharedKeys.v24255, maskMove16), (EN.Certificate.SharedKeys.v18078, maskMove37), (EN.Certificate.SharedKeys.v21850, maskMove38), (EN.Certificate.SharedKeys.v18839, maskMove39), (EN.Certificate.SharedKeys.v22495, maskMove40), (EN.Certificate.SharedKeys.v24706, maskMove21), (EN.Certificate.SharedKeys.v24751, maskMove22), (EN.Certificate.SharedKeys.v24796, maskMove23), (EN.Certificate.SharedKeys.v24851, maskMove24), (EN.Certificate.SharedKeys.v24644, maskMove45), (EN.Certificate.SharedKeys.v24671, maskMove46), (EN.Certificate.SharedKeys.v24797, maskMove47), (EN.Certificate.SharedKeys.v24852, maskMove48), (EN.Certificate.SharedKeys.v24927, maskMove29), (EN.Certificate.SharedKeys.v24982, maskMove30), (EN.Certificate.SharedKeys.v25014, maskMove31), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2480115) 67108864, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04735, maskMove97), (EN.Certificate.SharedKeys.v16687, maskMove1), (EN.Certificate.SharedKeys.v16786, maskMove2), (EN.Certificate.SharedKeys.v17986, maskMove3), (EN.Certificate.SharedKeys.v18106, maskMove4), (EN.Certificate.SharedKeys.v21633, maskMove5), (EN.Certificate.SharedKeys.v21657, maskMove6), (EN.Certificate.SharedKeys.v21814, maskMove7), (EN.Certificate.SharedKeys.v21884, maskMove8), (EN.Certificate.SharedKeys.v18209, maskMove114), (EN.Certificate.SharedKeys.v18291, maskMove106), (EN.Certificate.SharedKeys.v22165, maskMove11), (EN.Certificate.SharedKeys.v22255, maskMove12), (EN.Certificate.SharedKeys.v22162, maskMove13), (EN.Certificate.SharedKeys.v22252, maskMove14), (EN.Certificate.SharedKeys.v24224, maskMove15), (EN.Certificate.SharedKeys.v24255, maskMove16), (EN.Certificate.SharedKeys.v24472, maskMove17), (EN.Certificate.SharedKeys.v24505, maskMove18), (EN.Certificate.SharedKeys.v24643, maskMove19), (EN.Certificate.SharedKeys.v24670, maskMove20), (EN.Certificate.SharedKeys.v24706, maskMove21), (EN.Certificate.SharedKeys.v24751, maskMove22), (EN.Certificate.SharedKeys.v24796, maskMove23), (EN.Certificate.SharedKeys.v24851, maskMove24), (EN.Certificate.SharedKeys.v24866, maskMove115), (EN.Certificate.SharedKeys.v24883, maskMove107), (EN.Certificate.SharedKeys.v24926, maskMove27), (EN.Certificate.SharedKeys.v24981, maskMove28), (EN.Certificate.SharedKeys.v24927, maskMove29), (EN.Certificate.SharedKeys.v24982, maskMove30), (EN.Certificate.SharedKeys.v25014, maskMove31), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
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
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (152663) 2097152, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04734, maskMove0), (EN.Certificate.SharedKeys.v16685, maskMove1), (EN.Certificate.SharedKeys.v16785, maskMove2), (EN.Certificate.SharedKeys.v21634, maskMove3), (EN.Certificate.SharedKeys.v21659, maskMove4), (EN.Certificate.SharedKeys.v17988, maskMove5), (EN.Certificate.SharedKeys.v18108, maskMove6), (EN.Certificate.SharedKeys.v21817, maskMove7), (EN.Certificate.SharedKeys.v21887, maskMove8), (EN.Certificate.SharedKeys.v18209, maskMove9), (EN.Certificate.SharedKeys.v18291, maskMove10), (EN.Certificate.SharedKeys.v22165, maskMove11), (EN.Certificate.SharedKeys.v22255, maskMove12), (EN.Certificate.SharedKeys.v22162, maskMove13), (EN.Certificate.SharedKeys.v22252, maskMove14), (EN.Certificate.SharedKeys.v24224, maskMove15), (EN.Certificate.SharedKeys.v24255, maskMove16), (EN.Certificate.SharedKeys.v24470, maskMove17), (EN.Certificate.SharedKeys.v24504, maskMove18), (EN.Certificate.SharedKeys.v24707, maskMove19), (EN.Certificate.SharedKeys.v24752, maskMove20), (EN.Certificate.SharedKeys.v24644, maskMove21), (EN.Certificate.SharedKeys.v24671, maskMove22), (EN.Certificate.SharedKeys.v24797, maskMove23), (EN.Certificate.SharedKeys.v24852, maskMove24), (EN.Certificate.SharedKeys.v24866, maskMove25), (EN.Certificate.SharedKeys.v24883, maskMove26), (EN.Certificate.SharedKeys.v24926, maskMove27), (EN.Certificate.SharedKeys.v24981, maskMove28), (EN.Certificate.SharedKeys.v24927, maskMove29), (EN.Certificate.SharedKeys.v24982, maskMove30), (EN.Certificate.SharedKeys.v25014, maskMove31), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-422593) 16777216, #[(⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04733, maskMove0), (EN.Certificate.SharedKeys.v17921, maskMove33), (EN.Certificate.SharedKeys.v21760, maskMove34), (EN.Certificate.SharedKeys.v18071, maskMove35), (EN.Certificate.SharedKeys.v21841, maskMove36), (EN.Certificate.SharedKeys.v18078, maskMove37), (EN.Certificate.SharedKeys.v21850, maskMove38), (EN.Certificate.SharedKeys.v18839, maskMove39), (EN.Certificate.SharedKeys.v22495, maskMove40), (EN.Certificate.SharedKeys.v24472, maskMove41), (EN.Certificate.SharedKeys.v24505, maskMove42), (EN.Certificate.SharedKeys.v24643, maskMove43), (EN.Certificate.SharedKeys.v24670, maskMove44), (EN.Certificate.SharedKeys.v24706, maskMove45), (EN.Certificate.SharedKeys.v24751, maskMove46), (EN.Certificate.SharedKeys.v24796, maskMove47), (EN.Certificate.SharedKeys.v24851, maskMove48), (EN.Certificate.SharedKeys.v24470, maskMove17), (EN.Certificate.SharedKeys.v24504, maskMove18), (EN.Certificate.SharedKeys.v24707, maskMove19), (EN.Certificate.SharedKeys.v24752, maskMove20), (EN.Certificate.SharedKeys.v24644, maskMove21), (EN.Certificate.SharedKeys.v24671, maskMove22), (EN.Certificate.SharedKeys.v24797, maskMove23), (EN.Certificate.SharedKeys.v24852, maskMove24), (EN.Certificate.SharedKeys.v24866, maskMove25), (EN.Certificate.SharedKeys.v24883, maskMove26), (EN.Certificate.SharedKeys.v24926, maskMove27), (EN.Certificate.SharedKeys.v24981, maskMove28), (EN.Certificate.SharedKeys.v24927, maskMove29), (EN.Certificate.SharedKeys.v24982, maskMove30), (EN.Certificate.SharedKeys.v25014, maskMove31), (EN.Certificate.SharedKeys.v25052, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, maskMove49), (EN.Certificate.SharedKeys.v00027, maskMove50), (EN.Certificate.SharedKeys.v00074, maskMove51)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, maskMove49), (EN.Certificate.SharedKeys.v00017, maskMove52), (EN.Certificate.SharedKeys.v00074, maskMove51)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4265115) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 3]⟩, -1), (⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00015, maskMove52), (EN.Certificate.SharedKeys.v00231, maskMove53), (EN.Certificate.SharedKeys.v00405, maskMove54), (EN.Certificate.SharedKeys.v00472, maskMove55), (EN.Certificate.SharedKeys.v00577, maskMove56)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-185343) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 2]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00029, maskMove52), (EN.Certificate.SharedKeys.v00115, maskMove57), (EN.Certificate.SharedKeys.v00271, maskMove58), (EN.Certificate.SharedKeys.v00405, maskMove54), (EN.Certificate.SharedKeys.v00577, maskMove56)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-315033) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00019, maskMove52), (EN.Certificate.SharedKeys.v00163, maskMove59), (EN.Certificate.SharedKeys.v00271, maskMove58), (EN.Certificate.SharedKeys.v00472, maskMove55), (EN.Certificate.SharedKeys.v00577, maskMove56)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (759123) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00233, maskMove60), (EN.Certificate.SharedKeys.v00872, maskMove61), (EN.Certificate.SharedKeys.v01250, maskMove62), (EN.Certificate.SharedKeys.v01910, maskMove63), (EN.Certificate.SharedKeys.v02157, maskMove64), (EN.Certificate.SharedKeys.v01425, maskMove65), (EN.Certificate.SharedKeys.v02255, maskMove66), (EN.Certificate.SharedKeys.v02780, maskMove67), (EN.Certificate.SharedKeys.v03063, maskMove68)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (78509) 8388608, #[(⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00243, maskMove60), (EN.Certificate.SharedKeys.v00815, maskMove69), (EN.Certificate.SharedKeys.v01250, maskMove62), (EN.Certificate.SharedKeys.v01381, maskMove70), (EN.Certificate.SharedKeys.v02157, maskMove64), (EN.Certificate.SharedKeys.v01970, maskMove71), (EN.Certificate.SharedKeys.v02255, maskMove66), (EN.Certificate.SharedKeys.v02725, maskMove72), (EN.Certificate.SharedKeys.v03063, maskMove68)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-158995) 8388608, #[(⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00230, maskMove60), (EN.Certificate.SharedKeys.v01086, maskMove73), (EN.Certificate.SharedKeys.v01381, maskMove70), (EN.Certificate.SharedKeys.v01910, maskMove63), (EN.Certificate.SharedKeys.v02157, maskMove64), (EN.Certificate.SharedKeys.v02522, maskMove74), (EN.Certificate.SharedKeys.v02725, maskMove72), (EN.Certificate.SharedKeys.v02780, maskMove67), (EN.Certificate.SharedKeys.v03063, maskMove68)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (920441) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00229, maskMove60), (EN.Certificate.SharedKeys.v01009, maskMove75), (EN.Certificate.SharedKeys.v01970, maskMove71), (EN.Certificate.SharedKeys.v01425, maskMove65), (EN.Certificate.SharedKeys.v02255, maskMove66), (EN.Certificate.SharedKeys.v02522, maskMove74), (EN.Certificate.SharedKeys.v02725, maskMove72), (EN.Certificate.SharedKeys.v02780, maskMove67), (EN.Certificate.SharedKeys.v03063, maskMove68)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2089243) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01082, maskMove76), (EN.Certificate.SharedKeys.v04745, maskMove77), (EN.Certificate.SharedKeys.v05147, maskMove78), (EN.Certificate.SharedKeys.v05196, maskMove79), (EN.Certificate.SharedKeys.v05867, maskMove80), (EN.Certificate.SharedKeys.v07096, maskMove81), (EN.Certificate.SharedKeys.v08277, maskMove82), (EN.Certificate.SharedKeys.v08573, maskMove83), (EN.Certificate.SharedKeys.v08764, maskMove84), (EN.Certificate.SharedKeys.v07077, maskMove85), (EN.Certificate.SharedKeys.v08646, maskMove86), (EN.Certificate.SharedKeys.v08335, maskMove87), (EN.Certificate.SharedKeys.v08904, maskMove88), (EN.Certificate.SharedKeys.v09795, maskMove89), (EN.Certificate.SharedKeys.v10012, maskMove90), (EN.Certificate.SharedKeys.v10047, maskMove91), (EN.Certificate.SharedKeys.v10207, maskMove92)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (145183) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01091, maskMove76), (EN.Certificate.SharedKeys.v03926, maskMove93), (EN.Certificate.SharedKeys.v04248, maskMove94), (EN.Certificate.SharedKeys.v05147, maskMove78), (EN.Certificate.SharedKeys.v05867, maskMove80), (EN.Certificate.SharedKeys.v05451, maskMove95), (EN.Certificate.SharedKeys.v06300, maskMove96), (EN.Certificate.SharedKeys.v08277, maskMove82), (EN.Certificate.SharedKeys.v08764, maskMove84), (EN.Certificate.SharedKeys.v06026, maskMove97), (EN.Certificate.SharedKeys.v06363, maskMove98), (EN.Certificate.SharedKeys.v08646, maskMove86), (EN.Certificate.SharedKeys.v08904, maskMove88), (EN.Certificate.SharedKeys.v09576, maskMove99), (EN.Certificate.SharedKeys.v09735, maskMove100), (EN.Certificate.SharedKeys.v10012, maskMove90), (EN.Certificate.SharedKeys.v10207, maskMove92)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1182773) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01086, maskMove76), (EN.Certificate.SharedKeys.v03964, maskMove101), (EN.Certificate.SharedKeys.v04248, maskMove94), (EN.Certificate.SharedKeys.v05196, maskMove79), (EN.Certificate.SharedKeys.v05867, maskMove80), (EN.Certificate.SharedKeys.v06001, maskMove102), (EN.Certificate.SharedKeys.v06300, maskMove96), (EN.Certificate.SharedKeys.v08573, maskMove83), (EN.Certificate.SharedKeys.v08764, maskMove84), (EN.Certificate.SharedKeys.v05468, maskMove103), (EN.Certificate.SharedKeys.v06363, maskMove98), (EN.Certificate.SharedKeys.v08335, maskMove87), (EN.Certificate.SharedKeys.v08904, maskMove88), (EN.Certificate.SharedKeys.v09602, maskMove104), (EN.Certificate.SharedKeys.v09735, maskMove100), (EN.Certificate.SharedKeys.v10047, maskMove91), (EN.Certificate.SharedKeys.v10207, maskMove92)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1819231) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01081, maskMove76), (EN.Certificate.SharedKeys.v04971, maskMove105), (EN.Certificate.SharedKeys.v05451, maskMove95), (EN.Certificate.SharedKeys.v06001, maskMove102), (EN.Certificate.SharedKeys.v06300, maskMove96), (EN.Certificate.SharedKeys.v07096, maskMove81), (EN.Certificate.SharedKeys.v08277, maskMove82), (EN.Certificate.SharedKeys.v08573, maskMove83), (EN.Certificate.SharedKeys.v08764, maskMove84), (EN.Certificate.SharedKeys.v09493, maskMove106), (EN.Certificate.SharedKeys.v09576, maskMove99), (EN.Certificate.SharedKeys.v09602, maskMove104), (EN.Certificate.SharedKeys.v09735, maskMove100), (EN.Certificate.SharedKeys.v09795, maskMove89), (EN.Certificate.SharedKeys.v10012, maskMove90), (EN.Certificate.SharedKeys.v10047, maskMove91), (EN.Certificate.SharedKeys.v10207, maskMove92)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (31765) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01080, maskMove76), (EN.Certificate.SharedKeys.v04940, maskMove107), (EN.Certificate.SharedKeys.v06026, maskMove97), (EN.Certificate.SharedKeys.v05468, maskMove103), (EN.Certificate.SharedKeys.v06363, maskMove98), (EN.Certificate.SharedKeys.v07077, maskMove85), (EN.Certificate.SharedKeys.v08646, maskMove86), (EN.Certificate.SharedKeys.v08335, maskMove87), (EN.Certificate.SharedKeys.v08904, maskMove88), (EN.Certificate.SharedKeys.v09493, maskMove106), (EN.Certificate.SharedKeys.v09576, maskMove99), (EN.Certificate.SharedKeys.v09602, maskMove104), (EN.Certificate.SharedKeys.v09735, maskMove100), (EN.Certificate.SharedKeys.v09795, maskMove89), (EN.Certificate.SharedKeys.v10012, maskMove90), (EN.Certificate.SharedKeys.v10047, maskMove91), (EN.Certificate.SharedKeys.v10207, maskMove92)]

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

end EN.Certificate.ReplayDegreeRows.Rows03984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04000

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
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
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
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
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
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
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
  source := 285
  destination := 62
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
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
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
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
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-34541) 8388608, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00231, maskMove0), (EN.Certificate.SharedKeys.v00871, maskMove1), (EN.Certificate.SharedKeys.v01248, maskMove2), (EN.Certificate.SharedKeys.v01908, maskMove3), (EN.Certificate.SharedKeys.v02155, maskMove4), (EN.Certificate.SharedKeys.v01424, maskMove5), (EN.Certificate.SharedKeys.v02254, maskMove6), (EN.Certificate.SharedKeys.v02779, maskMove7), (EN.Certificate.SharedKeys.v03061, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-519383) 33554432, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00241, maskMove0), (EN.Certificate.SharedKeys.v00812, maskMove9), (EN.Certificate.SharedKeys.v01248, maskMove2), (EN.Certificate.SharedKeys.v01375, maskMove10), (EN.Certificate.SharedKeys.v02155, maskMove4), (EN.Certificate.SharedKeys.v01969, maskMove11), (EN.Certificate.SharedKeys.v02254, maskMove6), (EN.Certificate.SharedKeys.v02720, maskMove12), (EN.Certificate.SharedKeys.v03061, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (4107581) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00226, maskMove0), (EN.Certificate.SharedKeys.v01007, maskMove13), (EN.Certificate.SharedKeys.v01969, maskMove11), (EN.Certificate.SharedKeys.v01424, maskMove5), (EN.Certificate.SharedKeys.v02254, maskMove6), (EN.Certificate.SharedKeys.v02514, maskMove14), (EN.Certificate.SharedKeys.v02720, maskMove12), (EN.Certificate.SharedKeys.v02779, maskMove7), (EN.Certificate.SharedKeys.v03061, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-6066445) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00228, maskMove0), (EN.Certificate.SharedKeys.v01079, maskMove15), (EN.Certificate.SharedKeys.v01375, maskMove10), (EN.Certificate.SharedKeys.v01908, maskMove3), (EN.Certificate.SharedKeys.v02155, maskMove4), (EN.Certificate.SharedKeys.v02514, maskMove14), (EN.Certificate.SharedKeys.v02720, maskMove12), (EN.Certificate.SharedKeys.v02779, maskMove7), (EN.Certificate.SharedKeys.v03061, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-241505) 16777216, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00872, maskMove9), (EN.Certificate.SharedKeys.v03830, maskMove16), (EN.Certificate.SharedKeys.v04063, maskMove17), (EN.Certificate.SharedKeys.v04117, maskMove18), (EN.Certificate.SharedKeys.v04632, maskMove19), (EN.Certificate.SharedKeys.v04835, maskMove20), (EN.Certificate.SharedKeys.v05389, maskMove21), (EN.Certificate.SharedKeys.v05680, maskMove22), (EN.Certificate.SharedKeys.v06649, maskMove23), (EN.Certificate.SharedKeys.v04837, maskMove24), (EN.Certificate.SharedKeys.v05391, maskMove25), (EN.Certificate.SharedKeys.v05681, maskMove26), (EN.Certificate.SharedKeys.v06650, maskMove27), (EN.Certificate.SharedKeys.v07210, maskMove28), (EN.Certificate.SharedKeys.v07560, maskMove29), (EN.Certificate.SharedKeys.v07708, maskMove30), (EN.Certificate.SharedKeys.v08062, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (5546691) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00868, maskMove9), (EN.Certificate.SharedKeys.v03885, maskMove32), (EN.Certificate.SharedKeys.v04063, maskMove17), (EN.Certificate.SharedKeys.v04539, maskMove33), (EN.Certificate.SharedKeys.v04632, maskMove19), (EN.Certificate.SharedKeys.v05046, maskMove34), (EN.Certificate.SharedKeys.v05389, maskMove21), (EN.Certificate.SharedKeys.v06397, maskMove35), (EN.Certificate.SharedKeys.v06649, maskMove23), (EN.Certificate.SharedKeys.v05048, maskMove36), (EN.Certificate.SharedKeys.v05391, maskMove25), (EN.Certificate.SharedKeys.v06398, maskMove37), (EN.Certificate.SharedKeys.v06650, maskMove27), (EN.Certificate.SharedKeys.v07470, maskMove38), (EN.Certificate.SharedKeys.v07560, maskMove29), (EN.Certificate.SharedKeys.v07862, maskMove39), (EN.Certificate.SharedKeys.v08062, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2478887) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00862, maskMove9), (EN.Certificate.SharedKeys.v04743, maskMove40), (EN.Certificate.SharedKeys.v04837, maskMove24), (EN.Certificate.SharedKeys.v05048, maskMove36), (EN.Certificate.SharedKeys.v05391, maskMove25), (EN.Certificate.SharedKeys.v05481, maskMove41), (EN.Certificate.SharedKeys.v05681, maskMove26), (EN.Certificate.SharedKeys.v06398, maskMove37), (EN.Certificate.SharedKeys.v06650, maskMove27), (EN.Certificate.SharedKeys.v07092, maskMove42), (EN.Certificate.SharedKeys.v07210, maskMove28), (EN.Certificate.SharedKeys.v07470, maskMove38), (EN.Certificate.SharedKeys.v07560, maskMove29), (EN.Certificate.SharedKeys.v07624, maskMove43), (EN.Certificate.SharedKeys.v07708, maskMove30), (EN.Certificate.SharedKeys.v07862, maskMove39), (EN.Certificate.SharedKeys.v08062, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (634693) 16777216, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00865, maskMove9), (EN.Certificate.SharedKeys.v03950, maskMove44), (EN.Certificate.SharedKeys.v04117, maskMove18), (EN.Certificate.SharedKeys.v04539, maskMove33), (EN.Certificate.SharedKeys.v04632, maskMove19), (EN.Certificate.SharedKeys.v05479, maskMove45), (EN.Certificate.SharedKeys.v05680, maskMove22), (EN.Certificate.SharedKeys.v06397, maskMove35), (EN.Certificate.SharedKeys.v06649, maskMove23), (EN.Certificate.SharedKeys.v05481, maskMove41), (EN.Certificate.SharedKeys.v05681, maskMove26), (EN.Certificate.SharedKeys.v06398, maskMove37), (EN.Certificate.SharedKeys.v06650, maskMove27), (EN.Certificate.SharedKeys.v07624, maskMove43), (EN.Certificate.SharedKeys.v07708, maskMove30), (EN.Certificate.SharedKeys.v07862, maskMove39), (EN.Certificate.SharedKeys.v08062, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8082767) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00863, maskMove9), (EN.Certificate.SharedKeys.v04740, maskMove46), (EN.Certificate.SharedKeys.v04835, maskMove20), (EN.Certificate.SharedKeys.v05046, maskMove34), (EN.Certificate.SharedKeys.v05389, maskMove21), (EN.Certificate.SharedKeys.v05479, maskMove45), (EN.Certificate.SharedKeys.v05680, maskMove22), (EN.Certificate.SharedKeys.v06397, maskMove35), (EN.Certificate.SharedKeys.v06649, maskMove23), (EN.Certificate.SharedKeys.v07092, maskMove42), (EN.Certificate.SharedKeys.v07210, maskMove28), (EN.Certificate.SharedKeys.v07470, maskMove38), (EN.Certificate.SharedKeys.v07560, maskMove29), (EN.Certificate.SharedKeys.v07624, maskMove43), (EN.Certificate.SharedKeys.v07708, maskMove30), (EN.Certificate.SharedKeys.v07862, maskMove39), (EN.Certificate.SharedKeys.v08062, maskMove31)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-617187) 8388608, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04745, maskMove47), (EN.Certificate.SharedKeys.v16184, maskMove48), (EN.Certificate.SharedKeys.v16719, maskMove49), (EN.Certificate.SharedKeys.v16721, maskMove50), (EN.Certificate.SharedKeys.v17961, maskMove51), (EN.Certificate.SharedKeys.v16790, maskMove52), (EN.Certificate.SharedKeys.v18113, maskMove53), (EN.Certificate.SharedKeys.v21660, maskMove54), (EN.Certificate.SharedKeys.v21893, maskMove55), (EN.Certificate.SharedKeys.v16787, maskMove56), (EN.Certificate.SharedKeys.v21665, maskMove57), (EN.Certificate.SharedKeys.v18118, maskMove58), (EN.Certificate.SharedKeys.v21902, maskMove59), (EN.Certificate.SharedKeys.v18296, maskMove60), (EN.Certificate.SharedKeys.v22270, maskMove61), (EN.Certificate.SharedKeys.v22261, maskMove62), (EN.Certificate.SharedKeys.v24266, maskMove63), (EN.Certificate.SharedKeys.v21758, maskMove64), (EN.Certificate.SharedKeys.v21837, maskMove65), (EN.Certificate.SharedKeys.v21848, maskMove66), (EN.Certificate.SharedKeys.v22492, maskMove67), (EN.Certificate.SharedKeys.v24515, maskMove68), (EN.Certificate.SharedKeys.v24672, maskMove69), (EN.Certificate.SharedKeys.v24753, maskMove70), (EN.Certificate.SharedKeys.v24853, maskMove71), (EN.Certificate.SharedKeys.v24513, maskMove72), (EN.Certificate.SharedKeys.v24755, maskMove73), (EN.Certificate.SharedKeys.v24674, maskMove74), (EN.Certificate.SharedKeys.v24855, maskMove75), (EN.Certificate.SharedKeys.v24884, maskMove76), (EN.Certificate.SharedKeys.v24983, maskMove77), (EN.Certificate.SharedKeys.v24985, maskMove78), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1636105) 67108864, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04744, maskMove47), (EN.Certificate.SharedKeys.v16219, maskMove80), (EN.Certificate.SharedKeys.v16719, maskMove49), (EN.Certificate.SharedKeys.v16871, maskMove81), (EN.Certificate.SharedKeys.v17961, maskMove51), (EN.Certificate.SharedKeys.v17985, maskMove82), (EN.Certificate.SharedKeys.v18113, maskMove53), (EN.Certificate.SharedKeys.v21813, maskMove83), (EN.Certificate.SharedKeys.v21893, maskMove55), (EN.Certificate.SharedKeys.v21639, maskMove84), (EN.Certificate.SharedKeys.v21665, maskMove57), (EN.Certificate.SharedKeys.v21820, maskMove85), (EN.Certificate.SharedKeys.v21902, maskMove59), (EN.Certificate.SharedKeys.v22180, maskMove86), (EN.Certificate.SharedKeys.v22270, maskMove61), (EN.Certificate.SharedKeys.v24235, maskMove87), (EN.Certificate.SharedKeys.v24266, maskMove63), (EN.Certificate.SharedKeys.v18068, maskMove88), (EN.Certificate.SharedKeys.v21837, maskMove65), (EN.Certificate.SharedKeys.v18837, maskMove89), (EN.Certificate.SharedKeys.v22492, maskMove67), (EN.Certificate.SharedKeys.v24645, maskMove90), (EN.Certificate.SharedKeys.v24672, maskMove69), (EN.Certificate.SharedKeys.v24798, maskMove91), (EN.Certificate.SharedKeys.v24853, maskMove71), (EN.Certificate.SharedKeys.v24710, maskMove92), (EN.Certificate.SharedKeys.v24755, maskMove73), (EN.Certificate.SharedKeys.v24800, maskMove93), (EN.Certificate.SharedKeys.v24855, maskMove75), (EN.Certificate.SharedKeys.v24928, maskMove94), (EN.Certificate.SharedKeys.v24983, maskMove77), (EN.Certificate.SharedKeys.v25015, maskMove95), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (168331) 67108864, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04743, maskMove47), (EN.Certificate.SharedKeys.v16229, maskMove96), (EN.Certificate.SharedKeys.v16721, maskMove50), (EN.Certificate.SharedKeys.v16871, maskMove81), (EN.Certificate.SharedKeys.v17961, maskMove51), (EN.Certificate.SharedKeys.v21636, maskMove97), (EN.Certificate.SharedKeys.v21660, maskMove54), (EN.Certificate.SharedKeys.v21813, maskMove83), (EN.Certificate.SharedKeys.v21893, maskMove55), (EN.Certificate.SharedKeys.v17989, maskMove98), (EN.Certificate.SharedKeys.v18118, maskMove58), (EN.Certificate.SharedKeys.v21820, maskMove85), (EN.Certificate.SharedKeys.v21902, maskMove59), (EN.Certificate.SharedKeys.v22171, maskMove99), (EN.Certificate.SharedKeys.v22261, maskMove62), (EN.Certificate.SharedKeys.v24235, maskMove87), (EN.Certificate.SharedKeys.v24266, maskMove63), (EN.Certificate.SharedKeys.v18077, maskMove100), (EN.Certificate.SharedKeys.v21848, maskMove66), (EN.Certificate.SharedKeys.v18837, maskMove89), (EN.Certificate.SharedKeys.v22492, maskMove67), (EN.Certificate.SharedKeys.v24708, maskMove101), (EN.Certificate.SharedKeys.v24753, maskMove70), (EN.Certificate.SharedKeys.v24798, maskMove91), (EN.Certificate.SharedKeys.v24853, maskMove71), (EN.Certificate.SharedKeys.v24647, maskMove102), (EN.Certificate.SharedKeys.v24674, maskMove74), (EN.Certificate.SharedKeys.v24800, maskMove93), (EN.Certificate.SharedKeys.v24855, maskMove75), (EN.Certificate.SharedKeys.v24930, maskMove103), (EN.Certificate.SharedKeys.v24985, maskMove78), (EN.Certificate.SharedKeys.v25015, maskMove95), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (2934019) 67108864, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04742, maskMove47), (EN.Certificate.SharedKeys.v16693, maskMove104), (EN.Certificate.SharedKeys.v16790, maskMove52), (EN.Certificate.SharedKeys.v17985, maskMove82), (EN.Certificate.SharedKeys.v18113, maskMove53), (EN.Certificate.SharedKeys.v21636, maskMove97), (EN.Certificate.SharedKeys.v21660, maskMove54), (EN.Certificate.SharedKeys.v21813, maskMove83), (EN.Certificate.SharedKeys.v21893, maskMove55), (EN.Certificate.SharedKeys.v18214, maskMove105), (EN.Certificate.SharedKeys.v18296, maskMove60), (EN.Certificate.SharedKeys.v22180, maskMove86), (EN.Certificate.SharedKeys.v22270, maskMove61), (EN.Certificate.SharedKeys.v22171, maskMove99), (EN.Certificate.SharedKeys.v22261, maskMove62), (EN.Certificate.SharedKeys.v24235, maskMove87), (EN.Certificate.SharedKeys.v24266, maskMove63), (EN.Certificate.SharedKeys.v24479, maskMove106), (EN.Certificate.SharedKeys.v24515, maskMove68), (EN.Certificate.SharedKeys.v24645, maskMove90), (EN.Certificate.SharedKeys.v24672, maskMove69), (EN.Certificate.SharedKeys.v24708, maskMove101), (EN.Certificate.SharedKeys.v24753, maskMove70), (EN.Certificate.SharedKeys.v24798, maskMove91), (EN.Certificate.SharedKeys.v24853, maskMove71), (EN.Certificate.SharedKeys.v24867, maskMove107), (EN.Certificate.SharedKeys.v24884, maskMove76), (EN.Certificate.SharedKeys.v24928, maskMove94), (EN.Certificate.SharedKeys.v24983, maskMove77), (EN.Certificate.SharedKeys.v24930, maskMove103), (EN.Certificate.SharedKeys.v24985, maskMove78), (EN.Certificate.SharedKeys.v25015, maskMove95), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (7367443) 67108864, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04741, maskMove47), (EN.Certificate.SharedKeys.v16688, maskMove108), (EN.Certificate.SharedKeys.v16787, maskMove56), (EN.Certificate.SharedKeys.v21639, maskMove84), (EN.Certificate.SharedKeys.v21665, maskMove57), (EN.Certificate.SharedKeys.v17989, maskMove98), (EN.Certificate.SharedKeys.v18118, maskMove58), (EN.Certificate.SharedKeys.v21820, maskMove85), (EN.Certificate.SharedKeys.v21902, maskMove59), (EN.Certificate.SharedKeys.v18214, maskMove105), (EN.Certificate.SharedKeys.v18296, maskMove60), (EN.Certificate.SharedKeys.v22180, maskMove86), (EN.Certificate.SharedKeys.v22270, maskMove61), (EN.Certificate.SharedKeys.v22171, maskMove99), (EN.Certificate.SharedKeys.v22261, maskMove62), (EN.Certificate.SharedKeys.v24235, maskMove87), (EN.Certificate.SharedKeys.v24266, maskMove63), (EN.Certificate.SharedKeys.v24476, maskMove109), (EN.Certificate.SharedKeys.v24513, maskMove72), (EN.Certificate.SharedKeys.v24710, maskMove92), (EN.Certificate.SharedKeys.v24755, maskMove73), (EN.Certificate.SharedKeys.v24647, maskMove102), (EN.Certificate.SharedKeys.v24674, maskMove74), (EN.Certificate.SharedKeys.v24800, maskMove93), (EN.Certificate.SharedKeys.v24855, maskMove75), (EN.Certificate.SharedKeys.v24867, maskMove107), (EN.Certificate.SharedKeys.v24884, maskMove76), (EN.Certificate.SharedKeys.v24928, maskMove94), (EN.Certificate.SharedKeys.v24983, maskMove77), (EN.Certificate.SharedKeys.v24930, maskMove103), (EN.Certificate.SharedKeys.v24985, maskMove78), (EN.Certificate.SharedKeys.v25015, maskMove95), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5350115) 33554432, #[(⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04740, maskMove47), (EN.Certificate.SharedKeys.v17922, maskMove110), (EN.Certificate.SharedKeys.v21758, maskMove64), (EN.Certificate.SharedKeys.v18068, maskMove88), (EN.Certificate.SharedKeys.v21837, maskMove65), (EN.Certificate.SharedKeys.v18077, maskMove100), (EN.Certificate.SharedKeys.v21848, maskMove66), (EN.Certificate.SharedKeys.v18837, maskMove89), (EN.Certificate.SharedKeys.v22492, maskMove67), (EN.Certificate.SharedKeys.v24479, maskMove106), (EN.Certificate.SharedKeys.v24515, maskMove68), (EN.Certificate.SharedKeys.v24645, maskMove90), (EN.Certificate.SharedKeys.v24672, maskMove69), (EN.Certificate.SharedKeys.v24708, maskMove101), (EN.Certificate.SharedKeys.v24753, maskMove70), (EN.Certificate.SharedKeys.v24798, maskMove91), (EN.Certificate.SharedKeys.v24853, maskMove71), (EN.Certificate.SharedKeys.v24476, maskMove109), (EN.Certificate.SharedKeys.v24513, maskMove72), (EN.Certificate.SharedKeys.v24710, maskMove92), (EN.Certificate.SharedKeys.v24755, maskMove73), (EN.Certificate.SharedKeys.v24647, maskMove102), (EN.Certificate.SharedKeys.v24674, maskMove74), (EN.Certificate.SharedKeys.v24800, maskMove93), (EN.Certificate.SharedKeys.v24855, maskMove75), (EN.Certificate.SharedKeys.v24867, maskMove107), (EN.Certificate.SharedKeys.v24884, maskMove76), (EN.Certificate.SharedKeys.v24928, maskMove94), (EN.Certificate.SharedKeys.v24983, maskMove77), (EN.Certificate.SharedKeys.v24930, maskMove103), (EN.Certificate.SharedKeys.v24985, maskMove78), (EN.Certificate.SharedKeys.v25015, maskMove95), (EN.Certificate.SharedKeys.v25053, maskMove79)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-349865) 2097152, #[(⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1884, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01100, maskMove111), (EN.Certificate.SharedKeys.v04750, maskMove112), (EN.Certificate.SharedKeys.v05161, maskMove113), (EN.Certificate.SharedKeys.v05161, maskMove114), (EN.Certificate.SharedKeys.v05872, maskMove115), (EN.Certificate.SharedKeys.v07090, maskMove116), (EN.Certificate.SharedKeys.v08294, maskMove117), (EN.Certificate.SharedKeys.v08592, maskMove118), (EN.Certificate.SharedKeys.v08799, maskMove119), (EN.Certificate.SharedKeys.v07090, maskMove120), (EN.Certificate.SharedKeys.v08592, maskMove121), (EN.Certificate.SharedKeys.v08294, maskMove122), (EN.Certificate.SharedKeys.v08799, maskMove123), (EN.Certificate.SharedKeys.v09798, maskMove124), (EN.Certificate.SharedKeys.v10026, maskMove125), (EN.Certificate.SharedKeys.v10026, maskMove126), (EN.Certificate.SharedKeys.v10213, maskMove127)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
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
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 16506
  destination := 760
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
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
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
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 8298
  destination := 692
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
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
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-712999) 16777216, #[(⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01104, maskMove0), (EN.Certificate.SharedKeys.v03946, maskMove1), (EN.Certificate.SharedKeys.v04253, maskMove2), (EN.Certificate.SharedKeys.v05161, maskMove3), (EN.Certificate.SharedKeys.v05872, maskMove4), (EN.Certificate.SharedKeys.v05456, maskMove5), (EN.Certificate.SharedKeys.v06314, maskMove6), (EN.Certificate.SharedKeys.v08294, maskMove7), (EN.Certificate.SharedKeys.v08799, maskMove8), (EN.Certificate.SharedKeys.v06007, maskMove9), (EN.Certificate.SharedKeys.v06314, maskMove10), (EN.Certificate.SharedKeys.v08592, maskMove11), (EN.Certificate.SharedKeys.v08799, maskMove12), (EN.Certificate.SharedKeys.v09588, maskMove13), (EN.Certificate.SharedKeys.v09741, maskMove14), (EN.Certificate.SharedKeys.v10026, maskMove15), (EN.Certificate.SharedKeys.v10213, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-712999) 16777216, #[(⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01104, maskMove0), (EN.Certificate.SharedKeys.v03946, maskMove1), (EN.Certificate.SharedKeys.v04253, maskMove2), (EN.Certificate.SharedKeys.v05161, maskMove3), (EN.Certificate.SharedKeys.v05872, maskMove4), (EN.Certificate.SharedKeys.v05456, maskMove5), (EN.Certificate.SharedKeys.v06314, maskMove6), (EN.Certificate.SharedKeys.v08294, maskMove7), (EN.Certificate.SharedKeys.v08799, maskMove8), (EN.Certificate.SharedKeys.v06007, maskMove9), (EN.Certificate.SharedKeys.v06314, maskMove10), (EN.Certificate.SharedKeys.v08592, maskMove11), (EN.Certificate.SharedKeys.v08799, maskMove12), (EN.Certificate.SharedKeys.v09588, maskMove13), (EN.Certificate.SharedKeys.v09741, maskMove14), (EN.Certificate.SharedKeys.v10026, maskMove15), (EN.Certificate.SharedKeys.v10213, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (2138491) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1883, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01099, maskMove0), (EN.Certificate.SharedKeys.v04958, maskMove17), (EN.Certificate.SharedKeys.v05456, maskMove5), (EN.Certificate.SharedKeys.v06007, maskMove18), (EN.Certificate.SharedKeys.v06314, maskMove6), (EN.Certificate.SharedKeys.v07090, maskMove19), (EN.Certificate.SharedKeys.v08294, maskMove7), (EN.Certificate.SharedKeys.v08592, maskMove20), (EN.Certificate.SharedKeys.v08799, maskMove8), (EN.Certificate.SharedKeys.v09502, maskMove21), (EN.Certificate.SharedKeys.v09588, maskMove13), (EN.Certificate.SharedKeys.v09588, maskMove22), (EN.Certificate.SharedKeys.v09741, maskMove14), (EN.Certificate.SharedKeys.v09798, maskMove23), (EN.Certificate.SharedKeys.v10026, maskMove15), (EN.Certificate.SharedKeys.v10026, maskMove24), (EN.Certificate.SharedKeys.v10213, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2138491) 67108864, #[(⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1883, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01099, maskMove0), (EN.Certificate.SharedKeys.v04958, maskMove17), (EN.Certificate.SharedKeys.v05456, maskMove5), (EN.Certificate.SharedKeys.v06007, maskMove18), (EN.Certificate.SharedKeys.v06314, maskMove6), (EN.Certificate.SharedKeys.v07090, maskMove19), (EN.Certificate.SharedKeys.v08294, maskMove7), (EN.Certificate.SharedKeys.v08592, maskMove20), (EN.Certificate.SharedKeys.v08799, maskMove8), (EN.Certificate.SharedKeys.v09502, maskMove21), (EN.Certificate.SharedKeys.v09588, maskMove13), (EN.Certificate.SharedKeys.v09588, maskMove22), (EN.Certificate.SharedKeys.v09741, maskMove14), (EN.Certificate.SharedKeys.v09798, maskMove23), (EN.Certificate.SharedKeys.v10026, maskMove15), (EN.Certificate.SharedKeys.v10026, maskMove24), (EN.Certificate.SharedKeys.v10213, maskMove16)]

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
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1000209) 8388608, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42233, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04750, maskMove25), (EN.Certificate.SharedKeys.v16185, maskMove26), (EN.Certificate.SharedKeys.v16720, maskMove27), (EN.Certificate.SharedKeys.v16720, maskMove28), (EN.Certificate.SharedKeys.v17962, maskMove29), (EN.Certificate.SharedKeys.v16789, maskMove30), (EN.Certificate.SharedKeys.v18115, maskMove31), (EN.Certificate.SharedKeys.v21662, maskMove32), (EN.Certificate.SharedKeys.v21896, maskMove33), (EN.Certificate.SharedKeys.v16789, maskMove34), (EN.Certificate.SharedKeys.v21662, maskMove35), (EN.Certificate.SharedKeys.v18115, maskMove36), (EN.Certificate.SharedKeys.v21896, maskMove37), (EN.Certificate.SharedKeys.v18297, maskMove38), (EN.Certificate.SharedKeys.v22264, maskMove39), (EN.Certificate.SharedKeys.v22264, maskMove40), (EN.Certificate.SharedKeys.v24267, maskMove41), (EN.Certificate.SharedKeys.v21759, maskMove42), (EN.Certificate.SharedKeys.v21839, maskMove43), (EN.Certificate.SharedKeys.v21839, maskMove44), (EN.Certificate.SharedKeys.v22493, maskMove45), (EN.Certificate.SharedKeys.v24514, maskMove46), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24754, maskMove48), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24514, maskMove50), (EN.Certificate.SharedKeys.v24754, maskMove51), (EN.Certificate.SharedKeys.v24673, maskMove52), (EN.Certificate.SharedKeys.v24854, maskMove53), (EN.Certificate.SharedKeys.v24885, maskMove54), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v24984, maskMove56), (EN.Certificate.SharedKeys.v25054, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1609943) 16777216, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04749, maskMove25), (EN.Certificate.SharedKeys.v16223, maskMove58), (EN.Certificate.SharedKeys.v16720, maskMove27), (EN.Certificate.SharedKeys.v16872, maskMove59), (EN.Certificate.SharedKeys.v17962, maskMove29), (EN.Certificate.SharedKeys.v17987, maskMove60), (EN.Certificate.SharedKeys.v18115, maskMove31), (EN.Certificate.SharedKeys.v21816, maskMove61), (EN.Certificate.SharedKeys.v21896, maskMove33), (EN.Certificate.SharedKeys.v21637, maskMove62), (EN.Certificate.SharedKeys.v21662, maskMove35), (EN.Certificate.SharedKeys.v21816, maskMove63), (EN.Certificate.SharedKeys.v21896, maskMove37), (EN.Certificate.SharedKeys.v22174, maskMove64), (EN.Certificate.SharedKeys.v22264, maskMove39), (EN.Certificate.SharedKeys.v24236, maskMove65), (EN.Certificate.SharedKeys.v24267, maskMove41), (EN.Certificate.SharedKeys.v18070, maskMove66), (EN.Certificate.SharedKeys.v21839, maskMove43), (EN.Certificate.SharedKeys.v18838, maskMove67), (EN.Certificate.SharedKeys.v22493, maskMove45), (EN.Certificate.SharedKeys.v24646, maskMove68), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24799, maskMove69), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24709, maskMove70), (EN.Certificate.SharedKeys.v24754, maskMove51), (EN.Certificate.SharedKeys.v24799, maskMove71), (EN.Certificate.SharedKeys.v24854, maskMove53), (EN.Certificate.SharedKeys.v24929, maskMove72), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v25016, maskMove73), (EN.Certificate.SharedKeys.v25054, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1609943) 16777216, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04749, maskMove25), (EN.Certificate.SharedKeys.v16223, maskMove58), (EN.Certificate.SharedKeys.v16720, maskMove27), (EN.Certificate.SharedKeys.v16872, maskMove59), (EN.Certificate.SharedKeys.v17962, maskMove29), (EN.Certificate.SharedKeys.v17987, maskMove60), (EN.Certificate.SharedKeys.v18115, maskMove31), (EN.Certificate.SharedKeys.v21816, maskMove61), (EN.Certificate.SharedKeys.v21896, maskMove33), (EN.Certificate.SharedKeys.v21637, maskMove62), (EN.Certificate.SharedKeys.v21662, maskMove35), (EN.Certificate.SharedKeys.v21816, maskMove63), (EN.Certificate.SharedKeys.v21896, maskMove37), (EN.Certificate.SharedKeys.v22174, maskMove64), (EN.Certificate.SharedKeys.v22264, maskMove39), (EN.Certificate.SharedKeys.v24236, maskMove65), (EN.Certificate.SharedKeys.v24267, maskMove41), (EN.Certificate.SharedKeys.v18070, maskMove66), (EN.Certificate.SharedKeys.v21839, maskMove43), (EN.Certificate.SharedKeys.v18838, maskMove67), (EN.Certificate.SharedKeys.v22493, maskMove45), (EN.Certificate.SharedKeys.v24646, maskMove68), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24799, maskMove69), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24709, maskMove70), (EN.Certificate.SharedKeys.v24754, maskMove51), (EN.Certificate.SharedKeys.v24799, maskMove71), (EN.Certificate.SharedKeys.v24854, maskMove53), (EN.Certificate.SharedKeys.v24929, maskMove72), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v25016, maskMove73), (EN.Certificate.SharedKeys.v25054, maskMove57)]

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
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (4713275) 67108864, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04748, maskMove25), (EN.Certificate.SharedKeys.v16690, maskMove74), (EN.Certificate.SharedKeys.v16789, maskMove30), (EN.Certificate.SharedKeys.v17987, maskMove60), (EN.Certificate.SharedKeys.v18115, maskMove31), (EN.Certificate.SharedKeys.v21637, maskMove75), (EN.Certificate.SharedKeys.v21662, maskMove32), (EN.Certificate.SharedKeys.v21816, maskMove61), (EN.Certificate.SharedKeys.v21896, maskMove33), (EN.Certificate.SharedKeys.v18215, maskMove76), (EN.Certificate.SharedKeys.v18297, maskMove38), (EN.Certificate.SharedKeys.v22174, maskMove64), (EN.Certificate.SharedKeys.v22264, maskMove39), (EN.Certificate.SharedKeys.v22174, maskMove77), (EN.Certificate.SharedKeys.v22264, maskMove40), (EN.Certificate.SharedKeys.v24236, maskMove65), (EN.Certificate.SharedKeys.v24267, maskMove41), (EN.Certificate.SharedKeys.v24478, maskMove78), (EN.Certificate.SharedKeys.v24514, maskMove46), (EN.Certificate.SharedKeys.v24646, maskMove68), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24709, maskMove79), (EN.Certificate.SharedKeys.v24754, maskMove48), (EN.Certificate.SharedKeys.v24799, maskMove69), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24868, maskMove80), (EN.Certificate.SharedKeys.v24885, maskMove54), (EN.Certificate.SharedKeys.v24929, maskMove72), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v24929, maskMove81), (EN.Certificate.SharedKeys.v24984, maskMove56), (EN.Certificate.SharedKeys.v25016, maskMove73), (EN.Certificate.SharedKeys.v25054, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (4713275) 67108864, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04748, maskMove25), (EN.Certificate.SharedKeys.v16690, maskMove74), (EN.Certificate.SharedKeys.v16789, maskMove30), (EN.Certificate.SharedKeys.v17987, maskMove60), (EN.Certificate.SharedKeys.v18115, maskMove31), (EN.Certificate.SharedKeys.v21637, maskMove75), (EN.Certificate.SharedKeys.v21662, maskMove32), (EN.Certificate.SharedKeys.v21816, maskMove61), (EN.Certificate.SharedKeys.v21896, maskMove33), (EN.Certificate.SharedKeys.v18215, maskMove76), (EN.Certificate.SharedKeys.v18297, maskMove38), (EN.Certificate.SharedKeys.v22174, maskMove64), (EN.Certificate.SharedKeys.v22264, maskMove39), (EN.Certificate.SharedKeys.v22174, maskMove77), (EN.Certificate.SharedKeys.v22264, maskMove40), (EN.Certificate.SharedKeys.v24236, maskMove65), (EN.Certificate.SharedKeys.v24267, maskMove41), (EN.Certificate.SharedKeys.v24478, maskMove78), (EN.Certificate.SharedKeys.v24514, maskMove46), (EN.Certificate.SharedKeys.v24646, maskMove68), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24709, maskMove79), (EN.Certificate.SharedKeys.v24754, maskMove48), (EN.Certificate.SharedKeys.v24799, maskMove69), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24868, maskMove80), (EN.Certificate.SharedKeys.v24885, maskMove54), (EN.Certificate.SharedKeys.v24929, maskMove72), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v24929, maskMove81), (EN.Certificate.SharedKeys.v24984, maskMove56), (EN.Certificate.SharedKeys.v25016, maskMove73), (EN.Certificate.SharedKeys.v25054, maskMove57)]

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
  replayPatternAt 4 ⟨659, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1226061) 67108864, #[(⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04747, maskMove25), (EN.Certificate.SharedKeys.v17923, maskMove82), (EN.Certificate.SharedKeys.v21759, maskMove42), (EN.Certificate.SharedKeys.v18070, maskMove66), (EN.Certificate.SharedKeys.v21839, maskMove43), (EN.Certificate.SharedKeys.v18070, maskMove83), (EN.Certificate.SharedKeys.v21839, maskMove44), (EN.Certificate.SharedKeys.v18838, maskMove67), (EN.Certificate.SharedKeys.v22493, maskMove45), (EN.Certificate.SharedKeys.v24478, maskMove78), (EN.Certificate.SharedKeys.v24514, maskMove46), (EN.Certificate.SharedKeys.v24646, maskMove68), (EN.Certificate.SharedKeys.v24673, maskMove47), (EN.Certificate.SharedKeys.v24709, maskMove79), (EN.Certificate.SharedKeys.v24754, maskMove48), (EN.Certificate.SharedKeys.v24799, maskMove69), (EN.Certificate.SharedKeys.v24854, maskMove49), (EN.Certificate.SharedKeys.v24478, maskMove84), (EN.Certificate.SharedKeys.v24514, maskMove50), (EN.Certificate.SharedKeys.v24709, maskMove70), (EN.Certificate.SharedKeys.v24754, maskMove51), (EN.Certificate.SharedKeys.v24646, maskMove85), (EN.Certificate.SharedKeys.v24673, maskMove52), (EN.Certificate.SharedKeys.v24799, maskMove71), (EN.Certificate.SharedKeys.v24854, maskMove53), (EN.Certificate.SharedKeys.v24868, maskMove80), (EN.Certificate.SharedKeys.v24885, maskMove54), (EN.Certificate.SharedKeys.v24929, maskMove72), (EN.Certificate.SharedKeys.v24984, maskMove55), (EN.Certificate.SharedKeys.v24929, maskMove81), (EN.Certificate.SharedKeys.v24984, maskMove56), (EN.Certificate.SharedKeys.v25016, maskMove73), (EN.Certificate.SharedKeys.v25054, maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1220425) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00419, maskMove86), (EN.Certificate.SharedKeys.v00954, maskMove87), (EN.Certificate.SharedKeys.v01632, maskMove88), (EN.Certificate.SharedKeys.v01632, maskMove89), (EN.Certificate.SharedKeys.v02369, maskMove90), (EN.Certificate.SharedKeys.v02434, maskMove91), (EN.Certificate.SharedKeys.v02941, maskMove92), (EN.Certificate.SharedKeys.v02941, maskMove93), (EN.Certificate.SharedKeys.v03476, maskMove94)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4752029) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00413, maskMove86), (EN.Certificate.SharedKeys.v01846, maskMove95), (EN.Certificate.SharedKeys.v02434, maskMove91), (EN.Certificate.SharedKeys.v02637, maskMove96), (EN.Certificate.SharedKeys.v02941, maskMove92), (EN.Certificate.SharedKeys.v02637, maskMove97), (EN.Certificate.SharedKeys.v02941, maskMove93), (EN.Certificate.SharedKeys.v03230, maskMove98), (EN.Certificate.SharedKeys.v03476, maskMove94)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-703055) 16777216, #[(⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00415, maskMove99), (EN.Certificate.SharedKeys.v01254, maskMove100), (EN.Certificate.SharedKeys.v01632, maskMove88), (EN.Certificate.SharedKeys.v02161, maskMove101), (EN.Certificate.SharedKeys.v02369, maskMove90), (EN.Certificate.SharedKeys.v02637, maskMove96), (EN.Certificate.SharedKeys.v02941, maskMove92), (EN.Certificate.SharedKeys.v03230, maskMove98), (EN.Certificate.SharedKeys.v03476, maskMove94)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-703055) 16777216, #[(⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-159163) 16777216, #[(⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01842, maskMove102), (EN.Certificate.SharedKeys.v04756, maskMove103), (EN.Certificate.SharedKeys.v06073, maskMove104), (EN.Certificate.SharedKeys.v07134, maskMove105), (EN.Certificate.SharedKeys.v08661, maskMove106), (EN.Certificate.SharedKeys.v07134, maskMove107), (EN.Certificate.SharedKeys.v08661, maskMove108), (EN.Certificate.SharedKeys.v11946, maskMove109), (EN.Certificate.SharedKeys.v12023, maskMove110), (EN.Certificate.SharedKeys.v07251, maskMove111), (EN.Certificate.SharedKeys.v12377, maskMove112), (EN.Certificate.SharedKeys.v09910, maskMove113), (EN.Certificate.SharedKeys.v12677, maskMove114), (EN.Certificate.SharedKeys.v09910, maskMove115), (EN.Certificate.SharedKeys.v12677, maskMove116), (EN.Certificate.SharedKeys.v13110, maskMove117), (EN.Certificate.SharedKeys.v13322, maskMove118)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-272495) 33554432, #[(⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01846, maskMove102), (EN.Certificate.SharedKeys.v04495, maskMove119), (EN.Certificate.SharedKeys.v06073, maskMove104), (EN.Certificate.SharedKeys.v06211, maskMove120), (EN.Certificate.SharedKeys.v08661, maskMove106), (EN.Certificate.SharedKeys.v06211, maskMove121), (EN.Certificate.SharedKeys.v08661, maskMove108), (EN.Certificate.SharedKeys.v09091, maskMove122), (EN.Certificate.SharedKeys.v12023, maskMove110), (EN.Certificate.SharedKeys.v12321, maskMove123), (EN.Certificate.SharedKeys.v12377, maskMove112), (EN.Certificate.SharedKeys.v12547, maskMove124), (EN.Certificate.SharedKeys.v12677, maskMove114), (EN.Certificate.SharedKeys.v12547, maskMove125), (EN.Certificate.SharedKeys.v12677, maskMove116), (EN.Certificate.SharedKeys.v12963, maskMove126), (EN.Certificate.SharedKeys.v13322, maskMove118)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04016
end
