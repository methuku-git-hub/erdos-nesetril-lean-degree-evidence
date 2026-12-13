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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659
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
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03840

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
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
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
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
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
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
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
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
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
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-327871) 16777216, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04700, maskMove0), (EN.Certificate.SharedKeys.v16176, maskMove1), (EN.Certificate.SharedKeys.v16694, maskMove2), (EN.Certificate.SharedKeys.v16701, maskMove3), (EN.Certificate.SharedKeys.v17942, maskMove4), (EN.Certificate.SharedKeys.v16773, maskMove5), (EN.Certificate.SharedKeys.v18083, maskMove6), (EN.Certificate.SharedKeys.v21643, maskMove7), (EN.Certificate.SharedKeys.v21858, maskMove8), (EN.Certificate.SharedKeys.v16778, maskMove9), (EN.Certificate.SharedKeys.v21649, maskMove10), (EN.Certificate.SharedKeys.v18098, maskMove11), (EN.Certificate.SharedKeys.v21875, maskMove12), (EN.Certificate.SharedKeys.v18282, maskMove13), (EN.Certificate.SharedKeys.v22235, maskMove14), (EN.Certificate.SharedKeys.v22243, maskMove15), (EN.Certificate.SharedKeys.v24243, maskMove16), (EN.Certificate.SharedKeys.v21752, maskMove17), (EN.Certificate.SharedKeys.v21822, maskMove18), (EN.Certificate.SharedKeys.v21843, maskMove19), (EN.Certificate.SharedKeys.v22483, maskMove20), (EN.Certificate.SharedKeys.v24488, maskMove21), (EN.Certificate.SharedKeys.v24654, maskMove22), (EN.Certificate.SharedKeys.v24741, maskMove23), (EN.Certificate.SharedKeys.v24841, maskMove24), (EN.Certificate.SharedKeys.v24495, maskMove25), (EN.Certificate.SharedKeys.v24746, maskMove26), (EN.Certificate.SharedKeys.v24662, maskMove27), (EN.Certificate.SharedKeys.v24846, maskMove28), (EN.Certificate.SharedKeys.v24873, maskMove29), (EN.Certificate.SharedKeys.v24971, maskMove30), (EN.Certificate.SharedKeys.v24976, maskMove31), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4487759) 67108864, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04699, maskMove0), (EN.Certificate.SharedKeys.v16214, maskMove33), (EN.Certificate.SharedKeys.v16694, maskMove2), (EN.Certificate.SharedKeys.v16859, maskMove34), (EN.Certificate.SharedKeys.v17942, maskMove4), (EN.Certificate.SharedKeys.v17975, maskMove35), (EN.Certificate.SharedKeys.v18083, maskMove6), (EN.Certificate.SharedKeys.v21801, maskMove36), (EN.Certificate.SharedKeys.v21858, maskMove8), (EN.Certificate.SharedKeys.v21627, maskMove37), (EN.Certificate.SharedKeys.v21649, maskMove10), (EN.Certificate.SharedKeys.v21806, maskMove38), (EN.Certificate.SharedKeys.v21875, maskMove12), (EN.Certificate.SharedKeys.v22145, maskMove39), (EN.Certificate.SharedKeys.v22235, maskMove14), (EN.Certificate.SharedKeys.v24212, maskMove40), (EN.Certificate.SharedKeys.v24243, maskMove16), (EN.Certificate.SharedKeys.v18055, maskMove41), (EN.Certificate.SharedKeys.v21822, maskMove18), (EN.Certificate.SharedKeys.v18829, maskMove42), (EN.Certificate.SharedKeys.v22483, maskMove20), (EN.Certificate.SharedKeys.v24627, maskMove43), (EN.Certificate.SharedKeys.v24654, maskMove22), (EN.Certificate.SharedKeys.v24786, maskMove44), (EN.Certificate.SharedKeys.v24841, maskMove24), (EN.Certificate.SharedKeys.v24701, maskMove45), (EN.Certificate.SharedKeys.v24746, maskMove26), (EN.Certificate.SharedKeys.v24791, maskMove46), (EN.Certificate.SharedKeys.v24846, maskMove28), (EN.Certificate.SharedKeys.v24916, maskMove47), (EN.Certificate.SharedKeys.v24971, maskMove30), (EN.Certificate.SharedKeys.v25008, maskMove48), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6392157) 67108864, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04698, maskMove0), (EN.Certificate.SharedKeys.v16224, maskMove49), (EN.Certificate.SharedKeys.v16701, maskMove3), (EN.Certificate.SharedKeys.v16859, maskMove34), (EN.Certificate.SharedKeys.v17942, maskMove4), (EN.Certificate.SharedKeys.v21621, maskMove50), (EN.Certificate.SharedKeys.v21643, maskMove7), (EN.Certificate.SharedKeys.v21801, maskMove36), (EN.Certificate.SharedKeys.v21858, maskMove8), (EN.Certificate.SharedKeys.v17979, maskMove51), (EN.Certificate.SharedKeys.v18098, maskMove11), (EN.Certificate.SharedKeys.v21806, maskMove38), (EN.Certificate.SharedKeys.v21875, maskMove12), (EN.Certificate.SharedKeys.v22153, maskMove52), (EN.Certificate.SharedKeys.v22243, maskMove15), (EN.Certificate.SharedKeys.v24212, maskMove40), (EN.Certificate.SharedKeys.v24243, maskMove16), (EN.Certificate.SharedKeys.v18073, maskMove53), (EN.Certificate.SharedKeys.v21843, maskMove19), (EN.Certificate.SharedKeys.v18829, maskMove42), (EN.Certificate.SharedKeys.v22483, maskMove20), (EN.Certificate.SharedKeys.v24696, maskMove54), (EN.Certificate.SharedKeys.v24741, maskMove23), (EN.Certificate.SharedKeys.v24786, maskMove44), (EN.Certificate.SharedKeys.v24841, maskMove24), (EN.Certificate.SharedKeys.v24635, maskMove55), (EN.Certificate.SharedKeys.v24662, maskMove27), (EN.Certificate.SharedKeys.v24791, maskMove46), (EN.Certificate.SharedKeys.v24846, maskMove28), (EN.Certificate.SharedKeys.v24921, maskMove56), (EN.Certificate.SharedKeys.v24976, maskMove31), (EN.Certificate.SharedKeys.v25008, maskMove48), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (5298855) 67108864, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04697, maskMove0), (EN.Certificate.SharedKeys.v16673, maskMove57), (EN.Certificate.SharedKeys.v16773, maskMove5), (EN.Certificate.SharedKeys.v17975, maskMove35), (EN.Certificate.SharedKeys.v18083, maskMove6), (EN.Certificate.SharedKeys.v21621, maskMove50), (EN.Certificate.SharedKeys.v21643, maskMove7), (EN.Certificate.SharedKeys.v21801, maskMove36), (EN.Certificate.SharedKeys.v21858, maskMove8), (EN.Certificate.SharedKeys.v18200, maskMove58), (EN.Certificate.SharedKeys.v18282, maskMove13), (EN.Certificate.SharedKeys.v22145, maskMove39), (EN.Certificate.SharedKeys.v22235, maskMove14), (EN.Certificate.SharedKeys.v22153, maskMove52), (EN.Certificate.SharedKeys.v22243, maskMove15), (EN.Certificate.SharedKeys.v24212, maskMove40), (EN.Certificate.SharedKeys.v24243, maskMove16), (EN.Certificate.SharedKeys.v24462, maskMove59), (EN.Certificate.SharedKeys.v24488, maskMove21), (EN.Certificate.SharedKeys.v24627, maskMove43), (EN.Certificate.SharedKeys.v24654, maskMove22), (EN.Certificate.SharedKeys.v24696, maskMove54), (EN.Certificate.SharedKeys.v24741, maskMove23), (EN.Certificate.SharedKeys.v24786, maskMove44), (EN.Certificate.SharedKeys.v24841, maskMove24), (EN.Certificate.SharedKeys.v24856, maskMove60), (EN.Certificate.SharedKeys.v24873, maskMove29), (EN.Certificate.SharedKeys.v24916, maskMove47), (EN.Certificate.SharedKeys.v24971, maskMove30), (EN.Certificate.SharedKeys.v24921, maskMove56), (EN.Certificate.SharedKeys.v24976, maskMove31), (EN.Certificate.SharedKeys.v25008, maskMove48), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (824613) 16777216, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04696, maskMove0), (EN.Certificate.SharedKeys.v16679, maskMove61), (EN.Certificate.SharedKeys.v16778, maskMove9), (EN.Certificate.SharedKeys.v21627, maskMove37), (EN.Certificate.SharedKeys.v21649, maskMove10), (EN.Certificate.SharedKeys.v17979, maskMove51), (EN.Certificate.SharedKeys.v18098, maskMove11), (EN.Certificate.SharedKeys.v21806, maskMove38), (EN.Certificate.SharedKeys.v21875, maskMove12), (EN.Certificate.SharedKeys.v18200, maskMove58), (EN.Certificate.SharedKeys.v18282, maskMove13), (EN.Certificate.SharedKeys.v22145, maskMove39), (EN.Certificate.SharedKeys.v22235, maskMove14), (EN.Certificate.SharedKeys.v22153, maskMove52), (EN.Certificate.SharedKeys.v22243, maskMove15), (EN.Certificate.SharedKeys.v24212, maskMove40), (EN.Certificate.SharedKeys.v24243, maskMove16), (EN.Certificate.SharedKeys.v24467, maskMove62), (EN.Certificate.SharedKeys.v24495, maskMove25), (EN.Certificate.SharedKeys.v24701, maskMove45), (EN.Certificate.SharedKeys.v24746, maskMove26), (EN.Certificate.SharedKeys.v24635, maskMove55), (EN.Certificate.SharedKeys.v24662, maskMove27), (EN.Certificate.SharedKeys.v24791, maskMove46), (EN.Certificate.SharedKeys.v24846, maskMove28), (EN.Certificate.SharedKeys.v24856, maskMove60), (EN.Certificate.SharedKeys.v24873, maskMove29), (EN.Certificate.SharedKeys.v24916, maskMove47), (EN.Certificate.SharedKeys.v24971, maskMove30), (EN.Certificate.SharedKeys.v24921, maskMove56), (EN.Certificate.SharedKeys.v24976, maskMove31), (EN.Certificate.SharedKeys.v25008, maskMove48), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (3861737) 67108864, #[(⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04695, maskMove0), (EN.Certificate.SharedKeys.v17918, maskMove63), (EN.Certificate.SharedKeys.v21752, maskMove17), (EN.Certificate.SharedKeys.v18055, maskMove41), (EN.Certificate.SharedKeys.v21822, maskMove18), (EN.Certificate.SharedKeys.v18073, maskMove53), (EN.Certificate.SharedKeys.v21843, maskMove19), (EN.Certificate.SharedKeys.v18829, maskMove42), (EN.Certificate.SharedKeys.v22483, maskMove20), (EN.Certificate.SharedKeys.v24462, maskMove59), (EN.Certificate.SharedKeys.v24488, maskMove21), (EN.Certificate.SharedKeys.v24627, maskMove43), (EN.Certificate.SharedKeys.v24654, maskMove22), (EN.Certificate.SharedKeys.v24696, maskMove54), (EN.Certificate.SharedKeys.v24741, maskMove23), (EN.Certificate.SharedKeys.v24786, maskMove44), (EN.Certificate.SharedKeys.v24841, maskMove24), (EN.Certificate.SharedKeys.v24467, maskMove62), (EN.Certificate.SharedKeys.v24495, maskMove25), (EN.Certificate.SharedKeys.v24701, maskMove45), (EN.Certificate.SharedKeys.v24746, maskMove26), (EN.Certificate.SharedKeys.v24635, maskMove55), (EN.Certificate.SharedKeys.v24662, maskMove27), (EN.Certificate.SharedKeys.v24791, maskMove46), (EN.Certificate.SharedKeys.v24846, maskMove28), (EN.Certificate.SharedKeys.v24856, maskMove60), (EN.Certificate.SharedKeys.v24873, maskMove29), (EN.Certificate.SharedKeys.v24916, maskMove47), (EN.Certificate.SharedKeys.v24971, maskMove30), (EN.Certificate.SharedKeys.v24921, maskMove56), (EN.Certificate.SharedKeys.v24976, maskMove31), (EN.Certificate.SharedKeys.v25008, maskMove48), (EN.Certificate.SharedKeys.v25046, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-6789727) 33554432, #[(⟨3, 3, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -2), (⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00065, maskMove64), (EN.Certificate.SharedKeys.v00156, maskMove65), (EN.Certificate.SharedKeys.v00355, maskMove66), (EN.Certificate.SharedKeys.v00355, maskMove67), (EN.Certificate.SharedKeys.v00626, maskMove68)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1006247) 33554432, #[(⟨3, 3, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00061, maskMove69), (EN.Certificate.SharedKeys.v00207, maskMove70), (EN.Certificate.SharedKeys.v00355, maskMove66), (EN.Certificate.SharedKeys.v00505, maskMove71), (EN.Certificate.SharedKeys.v00626, maskMove68)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1006247) 33554432, #[(⟨3, 3, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (5458243) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00211, maskMove72), (EN.Certificate.SharedKeys.v00782, maskMove73), (EN.Certificate.SharedKeys.v01157, maskMove74), (EN.Certificate.SharedKeys.v01325, maskMove75), (EN.Certificate.SharedKeys.v02081, maskMove76), (EN.Certificate.SharedKeys.v01877, maskMove77), (EN.Certificate.SharedKeys.v02119, maskMove78), (EN.Certificate.SharedKeys.v02657, maskMove79), (EN.Certificate.SharedKeys.v03045, maskMove80)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2567589) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00202, maskMove72), (EN.Certificate.SharedKeys.v01049, maskMove81), (EN.Certificate.SharedKeys.v01877, maskMove77), (EN.Certificate.SharedKeys.v01343, maskMove82), (EN.Certificate.SharedKeys.v02119, maskMove78), (EN.Certificate.SharedKeys.v02536, maskMove83), (EN.Certificate.SharedKeys.v02657, maskMove79), (EN.Certificate.SharedKeys.v02704, maskMove84), (EN.Certificate.SharedKeys.v03045, maskMove80)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-981601) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00207, maskMove72), (EN.Certificate.SharedKeys.v00795, maskMove85), (EN.Certificate.SharedKeys.v01157, maskMove74), (EN.Certificate.SharedKeys.v01860, maskMove86), (EN.Certificate.SharedKeys.v02081, maskMove76), (EN.Certificate.SharedKeys.v01343, maskMove82), (EN.Certificate.SharedKeys.v02119, maskMove78), (EN.Certificate.SharedKeys.v02704, maskMove84), (EN.Certificate.SharedKeys.v03045, maskMove80)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2899137) 16777216, #[(⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00204, maskMove72), (EN.Certificate.SharedKeys.v01034, maskMove87), (EN.Certificate.SharedKeys.v01325, maskMove75), (EN.Certificate.SharedKeys.v01860, maskMove86), (EN.Certificate.SharedKeys.v02081, maskMove76), (EN.Certificate.SharedKeys.v02536, maskMove83), (EN.Certificate.SharedKeys.v02657, maskMove79), (EN.Certificate.SharedKeys.v02704, maskMove84), (EN.Certificate.SharedKeys.v03045, maskMove80)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5041547) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01045, maskMove88), (EN.Certificate.SharedKeys.v04705, maskMove89), (EN.Certificate.SharedKeys.v05091, maskMove90), (EN.Certificate.SharedKeys.v05091, maskMove91), (EN.Certificate.SharedKeys.v05844, maskMove92), (EN.Certificate.SharedKeys.v07023, maskMove93), (EN.Certificate.SharedKeys.v08258, maskMove94), (EN.Certificate.SharedKeys.v08559, maskMove95), (EN.Certificate.SharedKeys.v08750, maskMove96), (EN.Certificate.SharedKeys.v07023, maskMove97), (EN.Certificate.SharedKeys.v08559, maskMove98), (EN.Certificate.SharedKeys.v08258, maskMove99), (EN.Certificate.SharedKeys.v08750, maskMove100), (EN.Certificate.SharedKeys.v09769, maskMove101), (EN.Certificate.SharedKeys.v09998, maskMove102), (EN.Certificate.SharedKeys.v09998, maskMove103), (EN.Certificate.SharedKeys.v10194, maskMove104)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (843445) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01049, maskMove88), (EN.Certificate.SharedKeys.v03913, maskMove105), (EN.Certificate.SharedKeys.v04232, maskMove106), (EN.Certificate.SharedKeys.v05091, maskMove90), (EN.Certificate.SharedKeys.v05844, maskMove92), (EN.Certificate.SharedKeys.v05445, maskMove107), (EN.Certificate.SharedKeys.v06286, maskMove108), (EN.Certificate.SharedKeys.v08258, maskMove94), (EN.Certificate.SharedKeys.v08750, maskMove96), (EN.Certificate.SharedKeys.v05989, maskMove109), (EN.Certificate.SharedKeys.v06286, maskMove110), (EN.Certificate.SharedKeys.v08559, maskMove98), (EN.Certificate.SharedKeys.v08750, maskMove100), (EN.Certificate.SharedKeys.v09569, maskMove111), (EN.Certificate.SharedKeys.v09722, maskMove112), (EN.Certificate.SharedKeys.v09998, maskMove102), (EN.Certificate.SharedKeys.v10194, maskMove104)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (843445) 67108864, #[(⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01049, maskMove88), (EN.Certificate.SharedKeys.v03913, maskMove105), (EN.Certificate.SharedKeys.v04232, maskMove106), (EN.Certificate.SharedKeys.v05091, maskMove90), (EN.Certificate.SharedKeys.v05844, maskMove92), (EN.Certificate.SharedKeys.v05445, maskMove107), (EN.Certificate.SharedKeys.v06286, maskMove108), (EN.Certificate.SharedKeys.v08258, maskMove94), (EN.Certificate.SharedKeys.v08750, maskMove96), (EN.Certificate.SharedKeys.v05989, maskMove109), (EN.Certificate.SharedKeys.v06286, maskMove110), (EN.Certificate.SharedKeys.v08559, maskMove98), (EN.Certificate.SharedKeys.v08750, maskMove100), (EN.Certificate.SharedKeys.v09569, maskMove111), (EN.Certificate.SharedKeys.v09722, maskMove112), (EN.Certificate.SharedKeys.v09998, maskMove102), (EN.Certificate.SharedKeys.v10194, maskMove104)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03856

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
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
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
  source := 24682
  destination := 1880
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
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
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1600109) 33554432, #[(⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01044, maskMove0), (EN.Certificate.SharedKeys.v04964, maskMove1), (EN.Certificate.SharedKeys.v05445, maskMove2), (EN.Certificate.SharedKeys.v05989, maskMove3), (EN.Certificate.SharedKeys.v06286, maskMove4), (EN.Certificate.SharedKeys.v07023, maskMove5), (EN.Certificate.SharedKeys.v08258, maskMove6), (EN.Certificate.SharedKeys.v08559, maskMove7), (EN.Certificate.SharedKeys.v08750, maskMove8), (EN.Certificate.SharedKeys.v09500, maskMove9), (EN.Certificate.SharedKeys.v09569, maskMove10), (EN.Certificate.SharedKeys.v09569, maskMove11), (EN.Certificate.SharedKeys.v09722, maskMove12), (EN.Certificate.SharedKeys.v09769, maskMove13), (EN.Certificate.SharedKeys.v09998, maskMove14), (EN.Certificate.SharedKeys.v09998, maskMove15), (EN.Certificate.SharedKeys.v10194, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1600109) 33554432, #[(⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1883, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01044, maskMove0), (EN.Certificate.SharedKeys.v04964, maskMove1), (EN.Certificate.SharedKeys.v05445, maskMove2), (EN.Certificate.SharedKeys.v05989, maskMove3), (EN.Certificate.SharedKeys.v06286, maskMove4), (EN.Certificate.SharedKeys.v07023, maskMove5), (EN.Certificate.SharedKeys.v08258, maskMove6), (EN.Certificate.SharedKeys.v08559, maskMove7), (EN.Certificate.SharedKeys.v08750, maskMove8), (EN.Certificate.SharedKeys.v09500, maskMove9), (EN.Certificate.SharedKeys.v09569, maskMove10), (EN.Certificate.SharedKeys.v09569, maskMove11), (EN.Certificate.SharedKeys.v09722, maskMove12), (EN.Certificate.SharedKeys.v09769, maskMove13), (EN.Certificate.SharedKeys.v09998, maskMove14), (EN.Certificate.SharedKeys.v09998, maskMove15), (EN.Certificate.SharedKeys.v10194, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-86151) 33554432, #[(⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00156, maskMove17), (EN.Certificate.SharedKeys.v00744, maskMove18), (EN.Certificate.SharedKeys.v00916, maskMove19), (EN.Certificate.SharedKeys.v00916, maskMove20), (EN.Certificate.SharedKeys.v01547, maskMove21), (EN.Certificate.SharedKeys.v00960, maskMove22), (EN.Certificate.SharedKeys.v01564, maskMove23), (EN.Certificate.SharedKeys.v01564, maskMove24), (EN.Certificate.SharedKeys.v01797, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (6096243) 67108864, #[(⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00149, maskMove26), (EN.Certificate.SharedKeys.v00777, maskMove27), (EN.Certificate.SharedKeys.v00916, maskMove19), (EN.Certificate.SharedKeys.v01299, maskMove28), (EN.Certificate.SharedKeys.v01547, maskMove21), (EN.Certificate.SharedKeys.v01316, maskMove29), (EN.Certificate.SharedKeys.v01564, maskMove23), (EN.Certificate.SharedKeys.v01716, maskMove30), (EN.Certificate.SharedKeys.v01797, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (6096243) 67108864, #[(⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5872849) 67108864, #[(⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00148, maskMove17), (EN.Certificate.SharedKeys.v00826, maskMove31), (EN.Certificate.SharedKeys.v00960, maskMove22), (EN.Certificate.SharedKeys.v01316, maskMove29), (EN.Certificate.SharedKeys.v01564, maskMove23), (EN.Certificate.SharedKeys.v01316, maskMove32), (EN.Certificate.SharedKeys.v01564, maskMove24), (EN.Certificate.SharedKeys.v01716, maskMove30), (EN.Certificate.SharedKeys.v01797, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-348161) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00782, maskMove33), (EN.Certificate.SharedKeys.v03802, maskMove34), (EN.Certificate.SharedKeys.v03981, maskMove35), (EN.Certificate.SharedKeys.v04081, maskMove36), (EN.Certificate.SharedKeys.v04573, maskMove37), (EN.Certificate.SharedKeys.v04761, maskMove38), (EN.Certificate.SharedKeys.v05230, maskMove39), (EN.Certificate.SharedKeys.v05548, maskMove40), (EN.Certificate.SharedKeys.v06468, maskMove41), (EN.Certificate.SharedKeys.v04765, maskMove42), (EN.Certificate.SharedKeys.v05235, maskMove43), (EN.Certificate.SharedKeys.v05554, maskMove44), (EN.Certificate.SharedKeys.v06474, maskMove45), (EN.Certificate.SharedKeys.v07137, maskMove46), (EN.Certificate.SharedKeys.v07505, maskMove47), (EN.Certificate.SharedKeys.v07656, maskMove48), (EN.Certificate.SharedKeys.v08030, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-815241) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00770, maskMove33), (EN.Certificate.SharedKeys.v04704, maskMove50), (EN.Certificate.SharedKeys.v04761, maskMove38), (EN.Certificate.SharedKeys.v04997, maskMove51), (EN.Certificate.SharedKeys.v05230, maskMove39), (EN.Certificate.SharedKeys.v05418, maskMove52), (EN.Certificate.SharedKeys.v05548, maskMove40), (EN.Certificate.SharedKeys.v06216, maskMove53), (EN.Certificate.SharedKeys.v06468, maskMove41), (EN.Certificate.SharedKeys.v07019, maskMove54), (EN.Certificate.SharedKeys.v07137, maskMove46), (EN.Certificate.SharedKeys.v07415, maskMove55), (EN.Certificate.SharedKeys.v07505, maskMove47), (EN.Certificate.SharedKeys.v07572, maskMove56), (EN.Certificate.SharedKeys.v07656, maskMove48), (EN.Certificate.SharedKeys.v07830, maskMove57), (EN.Certificate.SharedKeys.v08030, maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1771595) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00777, maskMove33), (EN.Certificate.SharedKeys.v03878, maskMove58), (EN.Certificate.SharedKeys.v03981, maskMove35), (EN.Certificate.SharedKeys.v04499, maskMove59), (EN.Certificate.SharedKeys.v04573, maskMove37), (EN.Certificate.SharedKeys.v04997, maskMove51), (EN.Certificate.SharedKeys.v05230, maskMove39), (EN.Certificate.SharedKeys.v06216, maskMove53), (EN.Certificate.SharedKeys.v06468, maskMove41), (EN.Certificate.SharedKeys.v05002, maskMove60), (EN.Certificate.SharedKeys.v05235, maskMove43), (EN.Certificate.SharedKeys.v06222, maskMove61), (EN.Certificate.SharedKeys.v06474, maskMove45), (EN.Certificate.SharedKeys.v07415, maskMove55), (EN.Certificate.SharedKeys.v07505, maskMove47), (EN.Certificate.SharedKeys.v07830, maskMove57), (EN.Certificate.SharedKeys.v08030, maskMove49)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (151265) 33554432, #[(⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00773, maskMove33), (EN.Certificate.SharedKeys.v03905, maskMove62), (EN.Certificate.SharedKeys.v04081, maskMove36), (EN.Certificate.SharedKeys.v04499, maskMove59), (EN.Certificate.SharedKeys.v04573, maskMove37), (EN.Certificate.SharedKeys.v05418, maskMove52), (EN.Certificate.SharedKeys.v05548, maskMove40), (EN.Certificate.SharedKeys.v06216, maskMove53), (EN.Certificate.SharedKeys.v06468, maskMove41), (EN.Certificate.SharedKeys.v05422, maskMove63), (EN.Certificate.SharedKeys.v05554, maskMove44), (EN.Certificate.SharedKeys.v06222, maskMove61), (EN.Certificate.SharedKeys.v06474, maskMove45), (EN.Certificate.SharedKeys.v07572, maskMove56), (EN.Certificate.SharedKeys.v07656, maskMove48), (EN.Certificate.SharedKeys.v07830, maskMove57), (EN.Certificate.SharedKeys.v08030, maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-492677) 8388608, #[(⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00769, maskMove33), (EN.Certificate.SharedKeys.v04707, maskMove64), (EN.Certificate.SharedKeys.v04765, maskMove42), (EN.Certificate.SharedKeys.v05002, maskMove60), (EN.Certificate.SharedKeys.v05235, maskMove43), (EN.Certificate.SharedKeys.v05422, maskMove63), (EN.Certificate.SharedKeys.v05554, maskMove44), (EN.Certificate.SharedKeys.v06222, maskMove61), (EN.Certificate.SharedKeys.v06474, maskMove45), (EN.Certificate.SharedKeys.v07019, maskMove54), (EN.Certificate.SharedKeys.v07137, maskMove46), (EN.Certificate.SharedKeys.v07415, maskMove55), (EN.Certificate.SharedKeys.v07505, maskMove47), (EN.Certificate.SharedKeys.v07572, maskMove56), (EN.Certificate.SharedKeys.v07656, maskMove48), (EN.Certificate.SharedKeys.v07830, maskMove57), (EN.Certificate.SharedKeys.v08030, maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-681261) 33554432, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04705, maskMove65), (EN.Certificate.SharedKeys.v16177, maskMove66), (EN.Certificate.SharedKeys.v16695, maskMove67), (EN.Certificate.SharedKeys.v16695, maskMove68), (EN.Certificate.SharedKeys.v17943, maskMove69), (EN.Certificate.SharedKeys.v16774, maskMove70), (EN.Certificate.SharedKeys.v18085, maskMove71), (EN.Certificate.SharedKeys.v21644, maskMove72), (EN.Certificate.SharedKeys.v21860, maskMove73), (EN.Certificate.SharedKeys.v16774, maskMove74), (EN.Certificate.SharedKeys.v21644, maskMove75), (EN.Certificate.SharedKeys.v18085, maskMove76), (EN.Certificate.SharedKeys.v21860, maskMove77), (EN.Certificate.SharedKeys.v18283, maskMove78), (EN.Certificate.SharedKeys.v22236, maskMove79), (EN.Certificate.SharedKeys.v22236, maskMove80), (EN.Certificate.SharedKeys.v24244, maskMove81), (EN.Certificate.SharedKeys.v21754, maskMove82), (EN.Certificate.SharedKeys.v21825, maskMove83), (EN.Certificate.SharedKeys.v21825, maskMove84), (EN.Certificate.SharedKeys.v22486, maskMove85), (EN.Certificate.SharedKeys.v24489, maskMove86), (EN.Certificate.SharedKeys.v24655, maskMove87), (EN.Certificate.SharedKeys.v24742, maskMove88), (EN.Certificate.SharedKeys.v24842, maskMove89), (EN.Certificate.SharedKeys.v24489, maskMove90), (EN.Certificate.SharedKeys.v24742, maskMove91), (EN.Certificate.SharedKeys.v24655, maskMove92), (EN.Certificate.SharedKeys.v24842, maskMove93), (EN.Certificate.SharedKeys.v24874, maskMove94), (EN.Certificate.SharedKeys.v24972, maskMove95), (EN.Certificate.SharedKeys.v24972, maskMove96), (EN.Certificate.SharedKeys.v25047, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-758541) 33554432, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04704, maskMove65), (EN.Certificate.SharedKeys.v16216, maskMove98), (EN.Certificate.SharedKeys.v16695, maskMove67), (EN.Certificate.SharedKeys.v16862, maskMove99), (EN.Certificate.SharedKeys.v17943, maskMove69), (EN.Certificate.SharedKeys.v17976, maskMove100), (EN.Certificate.SharedKeys.v18085, maskMove71), (EN.Certificate.SharedKeys.v21802, maskMove101), (EN.Certificate.SharedKeys.v21860, maskMove73), (EN.Certificate.SharedKeys.v21622, maskMove102), (EN.Certificate.SharedKeys.v21644, maskMove75), (EN.Certificate.SharedKeys.v21802, maskMove103), (EN.Certificate.SharedKeys.v21860, maskMove77), (EN.Certificate.SharedKeys.v22146, maskMove104), (EN.Certificate.SharedKeys.v22236, maskMove79), (EN.Certificate.SharedKeys.v24213, maskMove105), (EN.Certificate.SharedKeys.v24244, maskMove81), (EN.Certificate.SharedKeys.v18058, maskMove106), (EN.Certificate.SharedKeys.v21825, maskMove83), (EN.Certificate.SharedKeys.v18832, maskMove107), (EN.Certificate.SharedKeys.v22486, maskMove85), (EN.Certificate.SharedKeys.v24628, maskMove108), (EN.Certificate.SharedKeys.v24655, maskMove87), (EN.Certificate.SharedKeys.v24787, maskMove109), (EN.Certificate.SharedKeys.v24842, maskMove89), (EN.Certificate.SharedKeys.v24697, maskMove110), (EN.Certificate.SharedKeys.v24742, maskMove91), (EN.Certificate.SharedKeys.v24787, maskMove111), (EN.Certificate.SharedKeys.v24842, maskMove93), (EN.Certificate.SharedKeys.v24917, maskMove112), (EN.Certificate.SharedKeys.v24972, maskMove95), (EN.Certificate.SharedKeys.v25009, maskMove113), (EN.Certificate.SharedKeys.v25047, maskMove97)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-758541) 33554432, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04704, maskMove65), (EN.Certificate.SharedKeys.v16216, maskMove98), (EN.Certificate.SharedKeys.v16695, maskMove67), (EN.Certificate.SharedKeys.v16862, maskMove99), (EN.Certificate.SharedKeys.v17943, maskMove69), (EN.Certificate.SharedKeys.v17976, maskMove100), (EN.Certificate.SharedKeys.v18085, maskMove71), (EN.Certificate.SharedKeys.v21802, maskMove101), (EN.Certificate.SharedKeys.v21860, maskMove73), (EN.Certificate.SharedKeys.v21622, maskMove102), (EN.Certificate.SharedKeys.v21644, maskMove75), (EN.Certificate.SharedKeys.v21802, maskMove103), (EN.Certificate.SharedKeys.v21860, maskMove77), (EN.Certificate.SharedKeys.v22146, maskMove104), (EN.Certificate.SharedKeys.v22236, maskMove79), (EN.Certificate.SharedKeys.v24213, maskMove105), (EN.Certificate.SharedKeys.v24244, maskMove81), (EN.Certificate.SharedKeys.v18058, maskMove106), (EN.Certificate.SharedKeys.v21825, maskMove83), (EN.Certificate.SharedKeys.v18832, maskMove107), (EN.Certificate.SharedKeys.v22486, maskMove85), (EN.Certificate.SharedKeys.v24628, maskMove108), (EN.Certificate.SharedKeys.v24655, maskMove87), (EN.Certificate.SharedKeys.v24787, maskMove109), (EN.Certificate.SharedKeys.v24842, maskMove89), (EN.Certificate.SharedKeys.v24697, maskMove110), (EN.Certificate.SharedKeys.v24742, maskMove91), (EN.Certificate.SharedKeys.v24787, maskMove111), (EN.Certificate.SharedKeys.v24842, maskMove93), (EN.Certificate.SharedKeys.v24917, maskMove112), (EN.Certificate.SharedKeys.v24972, maskMove95), (EN.Certificate.SharedKeys.v25009, maskMove113), (EN.Certificate.SharedKeys.v25047, maskMove97)]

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
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-562177) 67108864, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04703, maskMove65), (EN.Certificate.SharedKeys.v16674, maskMove114), (EN.Certificate.SharedKeys.v16774, maskMove70), (EN.Certificate.SharedKeys.v17976, maskMove100), (EN.Certificate.SharedKeys.v18085, maskMove71), (EN.Certificate.SharedKeys.v21622, maskMove115), (EN.Certificate.SharedKeys.v21644, maskMove72), (EN.Certificate.SharedKeys.v21802, maskMove101), (EN.Certificate.SharedKeys.v21860, maskMove73), (EN.Certificate.SharedKeys.v18201, maskMove116), (EN.Certificate.SharedKeys.v18283, maskMove78), (EN.Certificate.SharedKeys.v22146, maskMove104), (EN.Certificate.SharedKeys.v22236, maskMove79), (EN.Certificate.SharedKeys.v22146, maskMove117), (EN.Certificate.SharedKeys.v22236, maskMove80), (EN.Certificate.SharedKeys.v24213, maskMove105), (EN.Certificate.SharedKeys.v24244, maskMove81), (EN.Certificate.SharedKeys.v24463, maskMove118), (EN.Certificate.SharedKeys.v24489, maskMove86), (EN.Certificate.SharedKeys.v24628, maskMove108), (EN.Certificate.SharedKeys.v24655, maskMove87), (EN.Certificate.SharedKeys.v24697, maskMove119), (EN.Certificate.SharedKeys.v24742, maskMove88), (EN.Certificate.SharedKeys.v24787, maskMove109), (EN.Certificate.SharedKeys.v24842, maskMove89), (EN.Certificate.SharedKeys.v24857, maskMove120), (EN.Certificate.SharedKeys.v24874, maskMove94), (EN.Certificate.SharedKeys.v24917, maskMove112), (EN.Certificate.SharedKeys.v24972, maskMove95), (EN.Certificate.SharedKeys.v24917, maskMove121), (EN.Certificate.SharedKeys.v24972, maskMove96), (EN.Certificate.SharedKeys.v25009, maskMove113), (EN.Certificate.SharedKeys.v25047, maskMove97)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-562177) 67108864, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41958, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04703, maskMove65), (EN.Certificate.SharedKeys.v16674, maskMove114), (EN.Certificate.SharedKeys.v16774, maskMove70), (EN.Certificate.SharedKeys.v17976, maskMove100), (EN.Certificate.SharedKeys.v18085, maskMove71), (EN.Certificate.SharedKeys.v21622, maskMove115), (EN.Certificate.SharedKeys.v21644, maskMove72), (EN.Certificate.SharedKeys.v21802, maskMove101), (EN.Certificate.SharedKeys.v21860, maskMove73), (EN.Certificate.SharedKeys.v18201, maskMove116), (EN.Certificate.SharedKeys.v18283, maskMove78), (EN.Certificate.SharedKeys.v22146, maskMove104), (EN.Certificate.SharedKeys.v22236, maskMove79), (EN.Certificate.SharedKeys.v22146, maskMove117), (EN.Certificate.SharedKeys.v22236, maskMove80), (EN.Certificate.SharedKeys.v24213, maskMove105), (EN.Certificate.SharedKeys.v24244, maskMove81), (EN.Certificate.SharedKeys.v24463, maskMove118), (EN.Certificate.SharedKeys.v24489, maskMove86), (EN.Certificate.SharedKeys.v24628, maskMove108), (EN.Certificate.SharedKeys.v24655, maskMove87), (EN.Certificate.SharedKeys.v24697, maskMove119), (EN.Certificate.SharedKeys.v24742, maskMove88), (EN.Certificate.SharedKeys.v24787, maskMove109), (EN.Certificate.SharedKeys.v24842, maskMove89), (EN.Certificate.SharedKeys.v24857, maskMove120), (EN.Certificate.SharedKeys.v24874, maskMove94), (EN.Certificate.SharedKeys.v24917, maskMove112), (EN.Certificate.SharedKeys.v24972, maskMove95), (EN.Certificate.SharedKeys.v24917, maskMove121), (EN.Certificate.SharedKeys.v24972, maskMove96), (EN.Certificate.SharedKeys.v25009, maskMove113), (EN.Certificate.SharedKeys.v25047, maskMove97)]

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

end EN.Certificate.ReplayDegreeRows.Rows03856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03872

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
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-419491) 8388608, #[(⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04702, maskMove0), (EN.Certificate.SharedKeys.v17920, maskMove1), (EN.Certificate.SharedKeys.v21754, maskMove2), (EN.Certificate.SharedKeys.v18058, maskMove3), (EN.Certificate.SharedKeys.v21825, maskMove4), (EN.Certificate.SharedKeys.v18058, maskMove5), (EN.Certificate.SharedKeys.v21825, maskMove6), (EN.Certificate.SharedKeys.v18832, maskMove7), (EN.Certificate.SharedKeys.v22486, maskMove8), (EN.Certificate.SharedKeys.v24463, maskMove9), (EN.Certificate.SharedKeys.v24489, maskMove10), (EN.Certificate.SharedKeys.v24628, maskMove11), (EN.Certificate.SharedKeys.v24655, maskMove12), (EN.Certificate.SharedKeys.v24697, maskMove13), (EN.Certificate.SharedKeys.v24742, maskMove14), (EN.Certificate.SharedKeys.v24787, maskMove15), (EN.Certificate.SharedKeys.v24842, maskMove16), (EN.Certificate.SharedKeys.v24463, maskMove17), (EN.Certificate.SharedKeys.v24489, maskMove18), (EN.Certificate.SharedKeys.v24697, maskMove19), (EN.Certificate.SharedKeys.v24742, maskMove20), (EN.Certificate.SharedKeys.v24628, maskMove21), (EN.Certificate.SharedKeys.v24655, maskMove22), (EN.Certificate.SharedKeys.v24787, maskMove23), (EN.Certificate.SharedKeys.v24842, maskMove24), (EN.Certificate.SharedKeys.v24857, maskMove25), (EN.Certificate.SharedKeys.v24874, maskMove26), (EN.Certificate.SharedKeys.v24917, maskMove27), (EN.Certificate.SharedKeys.v24972, maskMove28), (EN.Certificate.SharedKeys.v24917, maskMove29), (EN.Certificate.SharedKeys.v24972, maskMove30), (EN.Certificate.SharedKeys.v25009, maskMove31), (EN.Certificate.SharedKeys.v25047, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3270317) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, maskMove33), (EN.Certificate.SharedKeys.v00153, maskMove34), (EN.Certificate.SharedKeys.v00349, maskMove35), (EN.Certificate.SharedKeys.v00354, maskMove36), (EN.Certificate.SharedKeys.v00624, maskMove37)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1245289) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00058, maskMove33), (EN.Certificate.SharedKeys.v00206, maskMove38), (EN.Certificate.SharedKeys.v00354, maskMove36), (EN.Certificate.SharedKeys.v00503, maskMove39), (EN.Certificate.SharedKeys.v00624, maskMove37)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3669041) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00060, maskMove33), (EN.Certificate.SharedKeys.v00201, maskMove40), (EN.Certificate.SharedKeys.v00349, maskMove35), (EN.Certificate.SharedKeys.v00503, maskMove39), (EN.Certificate.SharedKeys.v00624, maskMove37)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2229897) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00154, maskMove34), (EN.Certificate.SharedKeys.v00742, maskMove41), (EN.Certificate.SharedKeys.v00908, maskMove42), (EN.Certificate.SharedKeys.v00915, maskMove43), (EN.Certificate.SharedKeys.v01545, maskMove44), (EN.Certificate.SharedKeys.v00962, maskMove45), (EN.Certificate.SharedKeys.v01561, maskMove46), (EN.Certificate.SharedKeys.v01565, maskMove47), (EN.Certificate.SharedKeys.v01795, maskMove48)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (3639157) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00145, maskMove34), (EN.Certificate.SharedKeys.v00776, maskMove49), (EN.Certificate.SharedKeys.v00915, maskMove43), (EN.Certificate.SharedKeys.v01297, maskMove50), (EN.Certificate.SharedKeys.v01545, maskMove44), (EN.Certificate.SharedKeys.v01317, maskMove51), (EN.Certificate.SharedKeys.v01565, maskMove47), (EN.Certificate.SharedKeys.v01714, maskMove52), (EN.Certificate.SharedKeys.v01795, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2030273) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00143, maskMove34), (EN.Certificate.SharedKeys.v00831, maskMove53), (EN.Certificate.SharedKeys.v00962, maskMove45), (EN.Certificate.SharedKeys.v01313, maskMove54), (EN.Certificate.SharedKeys.v01561, maskMove46), (EN.Certificate.SharedKeys.v01317, maskMove51), (EN.Certificate.SharedKeys.v01565, maskMove47), (EN.Certificate.SharedKeys.v01714, maskMove52), (EN.Certificate.SharedKeys.v01795, maskMove48)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2332553) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00148, maskMove34), (EN.Certificate.SharedKeys.v00769, maskMove55), (EN.Certificate.SharedKeys.v00908, maskMove42), (EN.Certificate.SharedKeys.v01297, maskMove50), (EN.Certificate.SharedKeys.v01545, maskMove44), (EN.Certificate.SharedKeys.v01313, maskMove54), (EN.Certificate.SharedKeys.v01561, maskMove46), (EN.Certificate.SharedKeys.v01714, maskMove52), (EN.Certificate.SharedKeys.v01795, maskMove48)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (3869291) 67108864, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00835, maskMove56), (EN.Certificate.SharedKeys.v03819, maskMove57), (EN.Certificate.SharedKeys.v04031, maskMove58), (EN.Certificate.SharedKeys.v04105, maskMove59), (EN.Certificate.SharedKeys.v04603, maskMove60), (EN.Certificate.SharedKeys.v04796, maskMove61), (EN.Certificate.SharedKeys.v05312, maskMove62), (EN.Certificate.SharedKeys.v05589, maskMove63), (EN.Certificate.SharedKeys.v06516, maskMove64), (EN.Certificate.SharedKeys.v04799, maskMove65), (EN.Certificate.SharedKeys.v05314, maskMove66), (EN.Certificate.SharedKeys.v05590, maskMove67), (EN.Certificate.SharedKeys.v06517, maskMove68), (EN.Certificate.SharedKeys.v07163, maskMove69), (EN.Certificate.SharedKeys.v07536, maskMove70), (EN.Certificate.SharedKeys.v07686, maskMove71), (EN.Certificate.SharedKeys.v08049, maskMove72)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-325791) 16777216, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00825, maskMove56), (EN.Certificate.SharedKeys.v04711, maskMove73), (EN.Certificate.SharedKeys.v04799, maskMove65), (EN.Certificate.SharedKeys.v05022, maskMove74), (EN.Certificate.SharedKeys.v05314, maskMove66), (EN.Certificate.SharedKeys.v05424, maskMove75), (EN.Certificate.SharedKeys.v05590, maskMove67), (EN.Certificate.SharedKeys.v06265, maskMove76), (EN.Certificate.SharedKeys.v06517, maskMove68), (EN.Certificate.SharedKeys.v07045, maskMove77), (EN.Certificate.SharedKeys.v07163, maskMove69), (EN.Certificate.SharedKeys.v07446, maskMove78), (EN.Certificate.SharedKeys.v07536, maskMove70), (EN.Certificate.SharedKeys.v07602, maskMove79), (EN.Certificate.SharedKeys.v07686, maskMove71), (EN.Certificate.SharedKeys.v07849, maskMove80), (EN.Certificate.SharedKeys.v08049, maskMove72)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1244057) 33554432, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00831, maskMove56), (EN.Certificate.SharedKeys.v03889, maskMove81), (EN.Certificate.SharedKeys.v04031, maskMove58), (EN.Certificate.SharedKeys.v04521, maskMove82), (EN.Certificate.SharedKeys.v04603, maskMove60), (EN.Certificate.SharedKeys.v05020, maskMove83), (EN.Certificate.SharedKeys.v05312, maskMove62), (EN.Certificate.SharedKeys.v06264, maskMove84), (EN.Certificate.SharedKeys.v06516, maskMove64), (EN.Certificate.SharedKeys.v05022, maskMove74), (EN.Certificate.SharedKeys.v05314, maskMove66), (EN.Certificate.SharedKeys.v06265, maskMove76), (EN.Certificate.SharedKeys.v06517, maskMove68), (EN.Certificate.SharedKeys.v07446, maskMove78), (EN.Certificate.SharedKeys.v07536, maskMove70), (EN.Certificate.SharedKeys.v07849, maskMove80), (EN.Certificate.SharedKeys.v08049, maskMove72)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (3109371) 67108864, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00828, maskMove56), (EN.Certificate.SharedKeys.v03930, maskMove85), (EN.Certificate.SharedKeys.v04105, maskMove59), (EN.Certificate.SharedKeys.v04521, maskMove82), (EN.Certificate.SharedKeys.v04603, maskMove60), (EN.Certificate.SharedKeys.v05422, maskMove86), (EN.Certificate.SharedKeys.v05589, maskMove63), (EN.Certificate.SharedKeys.v06264, maskMove84), (EN.Certificate.SharedKeys.v06516, maskMove64), (EN.Certificate.SharedKeys.v05424, maskMove75), (EN.Certificate.SharedKeys.v05590, maskMove67), (EN.Certificate.SharedKeys.v06265, maskMove76), (EN.Certificate.SharedKeys.v06517, maskMove68), (EN.Certificate.SharedKeys.v07602, maskMove79), (EN.Certificate.SharedKeys.v07686, maskMove71), (EN.Certificate.SharedKeys.v07849, maskMove80), (EN.Certificate.SharedKeys.v08049, maskMove72)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-6866941) 67108864, #[(⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00826, maskMove56), (EN.Certificate.SharedKeys.v04707, maskMove87), (EN.Certificate.SharedKeys.v04796, maskMove61), (EN.Certificate.SharedKeys.v05020, maskMove83), (EN.Certificate.SharedKeys.v05312, maskMove62), (EN.Certificate.SharedKeys.v05422, maskMove86), (EN.Certificate.SharedKeys.v05589, maskMove63), (EN.Certificate.SharedKeys.v06264, maskMove84), (EN.Certificate.SharedKeys.v06516, maskMove64), (EN.Certificate.SharedKeys.v07045, maskMove77), (EN.Certificate.SharedKeys.v07163, maskMove69), (EN.Certificate.SharedKeys.v07446, maskMove78), (EN.Certificate.SharedKeys.v07536, maskMove70), (EN.Certificate.SharedKeys.v07602, maskMove79), (EN.Certificate.SharedKeys.v07686, maskMove71), (EN.Certificate.SharedKeys.v07849, maskMove80), (EN.Certificate.SharedKeys.v08049, maskMove72)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (3197829) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00210, maskMove88), (EN.Certificate.SharedKeys.v00780, maskMove56), (EN.Certificate.SharedKeys.v01156, maskMove89), (EN.Certificate.SharedKeys.v01324, maskMove90), (EN.Certificate.SharedKeys.v02080, maskMove91), (EN.Certificate.SharedKeys.v01874, maskMove92), (EN.Certificate.SharedKeys.v02117, maskMove93), (EN.Certificate.SharedKeys.v02656, maskMove94), (EN.Certificate.SharedKeys.v03044, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4353093) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00206, maskMove88), (EN.Certificate.SharedKeys.v00793, maskMove96), (EN.Certificate.SharedKeys.v01156, maskMove89), (EN.Certificate.SharedKeys.v01859, maskMove97), (EN.Certificate.SharedKeys.v02080, maskMove91), (EN.Certificate.SharedKeys.v01336, maskMove98), (EN.Certificate.SharedKeys.v02117, maskMove93), (EN.Certificate.SharedKeys.v02699, maskMove99), (EN.Certificate.SharedKeys.v03044, maskMove95)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1922205) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00203, maskMove88), (EN.Certificate.SharedKeys.v01033, maskMove100), (EN.Certificate.SharedKeys.v01324, maskMove90), (EN.Certificate.SharedKeys.v01859, maskMove97), (EN.Certificate.SharedKeys.v02080, maskMove91), (EN.Certificate.SharedKeys.v02535, maskMove101), (EN.Certificate.SharedKeys.v02656, maskMove94), (EN.Certificate.SharedKeys.v02699, maskMove99), (EN.Certificate.SharedKeys.v03044, maskMove95)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03888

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
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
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
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 2355
  destination := 2355
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 3379
  destination := 2859
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 18739
  destination := 2859
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 19763
  destination := 6823
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 133427
  destination := 2874
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 134451
  destination := 6829
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 149811
  destination := 39463
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 150835
  destination := 39527
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526643
  destination := 2874
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527667
  destination := 39463
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 543027
  destination := 6829
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 544051
  destination := 39527
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 657715
  destination := 6844
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 658739
  destination := 39542
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 674099
  destination := 39542
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675123
  destination := 41959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050931
  destination := 39522
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051955
  destination := 39526
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1067315
  destination := 39526
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1068339
  destination := 39654
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1182003
  destination := 42101
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1183027
  destination := 42219
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1198387
  destination := 42221
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1199411
  destination := 42223
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575219
  destination := 42101
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1576243
  destination := 42221
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1591603
  destination := 42219
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1592627
  destination := 42223
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1706291
  destination := 42233
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1707315
  destination := 42235
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1722675
  destination := 42235
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723699
  destination := 42239
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 3347
  destination := 2417
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 19731
  destination := 2922
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 134419
  destination := 6825
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 150803
  destination := 39525
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 527635
  destination := 39459
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 544019
  destination := 39525
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 658707
  destination := 39540
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 675091
  destination := 41958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1051923
  destination := 6828
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1068307
  destination := 7084
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182995
  destination := 42218
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1199379
  destination := 42222
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1576211
  destination := 42220
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1592595
  destination := 42222
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1707283
  destination := 42234
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1723667
  destination := 42238
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18707
  destination := 2417
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149779
  destination := 39459
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 542995
  destination := 6825
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674067
  destination := 39540
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1067283
  destination := 6828
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1198355
  destination := 42220
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1591571
  destination := 42218
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1722643
  destination := 42234
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133395
  destination := 2858
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 657683
  destination := 6840
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1181971
  destination := 42100
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1706259
  destination := 42232
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 526611
  destination := 2858
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1575187
  destination := 42100
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1050899
  destination := 6820
  witness := ⟨#[3, 0, 2, 4, 6, 1, 5], #[1, 5, 2, 0, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (5223205) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00201, maskMove0), (EN.Certificate.SharedKeys.v01043, maskMove1), (EN.Certificate.SharedKeys.v01874, maskMove2), (EN.Certificate.SharedKeys.v01336, maskMove3), (EN.Certificate.SharedKeys.v02117, maskMove4), (EN.Certificate.SharedKeys.v02535, maskMove5), (EN.Certificate.SharedKeys.v02656, maskMove6), (EN.Certificate.SharedKeys.v02699, maskMove7), (EN.Certificate.SharedKeys.v03044, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (916387) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00781, maskMove9), (EN.Certificate.SharedKeys.v03801, maskMove10), (EN.Certificate.SharedKeys.v03980, maskMove11), (EN.Certificate.SharedKeys.v04080, maskMove12), (EN.Certificate.SharedKeys.v04572, maskMove13), (EN.Certificate.SharedKeys.v04758, maskMove14), (EN.Certificate.SharedKeys.v05228, maskMove15), (EN.Certificate.SharedKeys.v05547, maskMove16), (EN.Certificate.SharedKeys.v06467, maskMove17), (EN.Certificate.SharedKeys.v04767, maskMove18), (EN.Certificate.SharedKeys.v05237, maskMove19), (EN.Certificate.SharedKeys.v05555, maskMove20), (EN.Certificate.SharedKeys.v06475, maskMove21), (EN.Certificate.SharedKeys.v07136, maskMove22), (EN.Certificate.SharedKeys.v07504, maskMove23), (EN.Certificate.SharedKeys.v07655, maskMove24), (EN.Certificate.SharedKeys.v08029, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-964581) 16777216, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00776, maskMove9), (EN.Certificate.SharedKeys.v03877, maskMove26), (EN.Certificate.SharedKeys.v03980, maskMove11), (EN.Certificate.SharedKeys.v04498, maskMove27), (EN.Certificate.SharedKeys.v04572, maskMove13), (EN.Certificate.SharedKeys.v04995, maskMove28), (EN.Certificate.SharedKeys.v05228, maskMove15), (EN.Certificate.SharedKeys.v06215, maskMove29), (EN.Certificate.SharedKeys.v06467, maskMove17), (EN.Certificate.SharedKeys.v05004, maskMove30), (EN.Certificate.SharedKeys.v05237, maskMove19), (EN.Certificate.SharedKeys.v06223, maskMove31), (EN.Certificate.SharedKeys.v06475, maskMove21), (EN.Certificate.SharedKeys.v07414, maskMove32), (EN.Certificate.SharedKeys.v07504, maskMove23), (EN.Certificate.SharedKeys.v07829, maskMove33), (EN.Certificate.SharedKeys.v08029, maskMove25)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2194565) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00767, maskMove9), (EN.Certificate.SharedKeys.v04710, maskMove34), (EN.Certificate.SharedKeys.v04767, maskMove18), (EN.Certificate.SharedKeys.v05004, maskMove30), (EN.Certificate.SharedKeys.v05237, maskMove19), (EN.Certificate.SharedKeys.v05423, maskMove35), (EN.Certificate.SharedKeys.v05555, maskMove20), (EN.Certificate.SharedKeys.v06223, maskMove31), (EN.Certificate.SharedKeys.v06475, maskMove21), (EN.Certificate.SharedKeys.v07018, maskMove36), (EN.Certificate.SharedKeys.v07136, maskMove22), (EN.Certificate.SharedKeys.v07414, maskMove32), (EN.Certificate.SharedKeys.v07504, maskMove23), (EN.Certificate.SharedKeys.v07571, maskMove37), (EN.Certificate.SharedKeys.v07655, maskMove24), (EN.Certificate.SharedKeys.v07829, maskMove33), (EN.Certificate.SharedKeys.v08029, maskMove25)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1324339) 33554432, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00772, maskMove9), (EN.Certificate.SharedKeys.v03904, maskMove38), (EN.Certificate.SharedKeys.v04080, maskMove12), (EN.Certificate.SharedKeys.v04498, maskMove27), (EN.Certificate.SharedKeys.v04572, maskMove13), (EN.Certificate.SharedKeys.v05417, maskMove39), (EN.Certificate.SharedKeys.v05547, maskMove16), (EN.Certificate.SharedKeys.v06215, maskMove29), (EN.Certificate.SharedKeys.v06467, maskMove17), (EN.Certificate.SharedKeys.v05423, maskMove35), (EN.Certificate.SharedKeys.v05555, maskMove20), (EN.Certificate.SharedKeys.v06223, maskMove31), (EN.Certificate.SharedKeys.v06475, maskMove21), (EN.Certificate.SharedKeys.v07571, maskMove37), (EN.Certificate.SharedKeys.v07655, maskMove24), (EN.Certificate.SharedKeys.v07829, maskMove33), (EN.Certificate.SharedKeys.v08029, maskMove25)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6005905) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00769, maskMove9), (EN.Certificate.SharedKeys.v04702, maskMove40), (EN.Certificate.SharedKeys.v04758, maskMove14), (EN.Certificate.SharedKeys.v04995, maskMove28), (EN.Certificate.SharedKeys.v05228, maskMove15), (EN.Certificate.SharedKeys.v05417, maskMove39), (EN.Certificate.SharedKeys.v05547, maskMove16), (EN.Certificate.SharedKeys.v06215, maskMove29), (EN.Certificate.SharedKeys.v06467, maskMove17), (EN.Certificate.SharedKeys.v07018, maskMove36), (EN.Certificate.SharedKeys.v07136, maskMove22), (EN.Certificate.SharedKeys.v07414, maskMove32), (EN.Certificate.SharedKeys.v07504, maskMove23), (EN.Certificate.SharedKeys.v07571, maskMove37), (EN.Certificate.SharedKeys.v07655, maskMove24), (EN.Certificate.SharedKeys.v07829, maskMove33), (EN.Certificate.SharedKeys.v08029, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5849967) 67108864, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04712, maskMove41), (EN.Certificate.SharedKeys.v16178, maskMove42), (EN.Certificate.SharedKeys.v16697, maskMove43), (EN.Certificate.SharedKeys.v16703, maskMove44), (EN.Certificate.SharedKeys.v17945, maskMove45), (EN.Certificate.SharedKeys.v16775, maskMove46), (EN.Certificate.SharedKeys.v18086, maskMove47), (EN.Certificate.SharedKeys.v21645, maskMove48), (EN.Certificate.SharedKeys.v21861, maskMove49), (EN.Certificate.SharedKeys.v16780, maskMove50), (EN.Certificate.SharedKeys.v21651, maskMove51), (EN.Certificate.SharedKeys.v18099, maskMove52), (EN.Certificate.SharedKeys.v21876, maskMove53), (EN.Certificate.SharedKeys.v18284, maskMove54), (EN.Certificate.SharedKeys.v22237, maskMove55), (EN.Certificate.SharedKeys.v22244, maskMove56), (EN.Certificate.SharedKeys.v24245, maskMove57), (EN.Certificate.SharedKeys.v21756, maskMove58), (EN.Certificate.SharedKeys.v21828, maskMove59), (EN.Certificate.SharedKeys.v21846, maskMove60), (EN.Certificate.SharedKeys.v22490, maskMove61), (EN.Certificate.SharedKeys.v24490, maskMove62), (EN.Certificate.SharedKeys.v24656, maskMove63), (EN.Certificate.SharedKeys.v24743, maskMove64), (EN.Certificate.SharedKeys.v24843, maskMove65), (EN.Certificate.SharedKeys.v24496, maskMove66), (EN.Certificate.SharedKeys.v24747, maskMove67), (EN.Certificate.SharedKeys.v24663, maskMove68), (EN.Certificate.SharedKeys.v24847, maskMove69), (EN.Certificate.SharedKeys.v24875, maskMove70), (EN.Certificate.SharedKeys.v24973, maskMove71), (EN.Certificate.SharedKeys.v24977, maskMove72), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1335849) 33554432, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04711, maskMove41), (EN.Certificate.SharedKeys.v16217, maskMove74), (EN.Certificate.SharedKeys.v16697, maskMove43), (EN.Certificate.SharedKeys.v16865, maskMove75), (EN.Certificate.SharedKeys.v17945, maskMove45), (EN.Certificate.SharedKeys.v17977, maskMove76), (EN.Certificate.SharedKeys.v18086, maskMove47), (EN.Certificate.SharedKeys.v21803, maskMove77), (EN.Certificate.SharedKeys.v21861, maskMove49), (EN.Certificate.SharedKeys.v21628, maskMove78), (EN.Certificate.SharedKeys.v21651, maskMove51), (EN.Certificate.SharedKeys.v21807, maskMove79), (EN.Certificate.SharedKeys.v21876, maskMove53), (EN.Certificate.SharedKeys.v22147, maskMove80), (EN.Certificate.SharedKeys.v22237, maskMove55), (EN.Certificate.SharedKeys.v24214, maskMove81), (EN.Certificate.SharedKeys.v24245, maskMove57), (EN.Certificate.SharedKeys.v18060, maskMove82), (EN.Certificate.SharedKeys.v21828, maskMove59), (EN.Certificate.SharedKeys.v18835, maskMove83), (EN.Certificate.SharedKeys.v22490, maskMove61), (EN.Certificate.SharedKeys.v24629, maskMove84), (EN.Certificate.SharedKeys.v24656, maskMove63), (EN.Certificate.SharedKeys.v24788, maskMove85), (EN.Certificate.SharedKeys.v24843, maskMove65), (EN.Certificate.SharedKeys.v24702, maskMove86), (EN.Certificate.SharedKeys.v24747, maskMove67), (EN.Certificate.SharedKeys.v24792, maskMove87), (EN.Certificate.SharedKeys.v24847, maskMove69), (EN.Certificate.SharedKeys.v24918, maskMove88), (EN.Certificate.SharedKeys.v24973, maskMove71), (EN.Certificate.SharedKeys.v25010, maskMove89), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (44129) 8388608, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04710, maskMove41), (EN.Certificate.SharedKeys.v16225, maskMove90), (EN.Certificate.SharedKeys.v16703, maskMove44), (EN.Certificate.SharedKeys.v16865, maskMove75), (EN.Certificate.SharedKeys.v17945, maskMove45), (EN.Certificate.SharedKeys.v21623, maskMove91), (EN.Certificate.SharedKeys.v21645, maskMove48), (EN.Certificate.SharedKeys.v21803, maskMove77), (EN.Certificate.SharedKeys.v21861, maskMove49), (EN.Certificate.SharedKeys.v17980, maskMove92), (EN.Certificate.SharedKeys.v18099, maskMove52), (EN.Certificate.SharedKeys.v21807, maskMove79), (EN.Certificate.SharedKeys.v21876, maskMove53), (EN.Certificate.SharedKeys.v22154, maskMove93), (EN.Certificate.SharedKeys.v22244, maskMove56), (EN.Certificate.SharedKeys.v24214, maskMove81), (EN.Certificate.SharedKeys.v24245, maskMove57), (EN.Certificate.SharedKeys.v18075, maskMove94), (EN.Certificate.SharedKeys.v21846, maskMove60), (EN.Certificate.SharedKeys.v18835, maskMove83), (EN.Certificate.SharedKeys.v22490, maskMove61), (EN.Certificate.SharedKeys.v24698, maskMove95), (EN.Certificate.SharedKeys.v24743, maskMove64), (EN.Certificate.SharedKeys.v24788, maskMove85), (EN.Certificate.SharedKeys.v24843, maskMove65), (EN.Certificate.SharedKeys.v24636, maskMove96), (EN.Certificate.SharedKeys.v24663, maskMove68), (EN.Certificate.SharedKeys.v24792, maskMove87), (EN.Certificate.SharedKeys.v24847, maskMove69), (EN.Certificate.SharedKeys.v24922, maskMove97), (EN.Certificate.SharedKeys.v24977, maskMove72), (EN.Certificate.SharedKeys.v25010, maskMove89), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4847859) 67108864, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04709, maskMove41), (EN.Certificate.SharedKeys.v16675, maskMove98), (EN.Certificate.SharedKeys.v16775, maskMove46), (EN.Certificate.SharedKeys.v17977, maskMove76), (EN.Certificate.SharedKeys.v18086, maskMove47), (EN.Certificate.SharedKeys.v21623, maskMove91), (EN.Certificate.SharedKeys.v21645, maskMove48), (EN.Certificate.SharedKeys.v21803, maskMove77), (EN.Certificate.SharedKeys.v21861, maskMove49), (EN.Certificate.SharedKeys.v18202, maskMove99), (EN.Certificate.SharedKeys.v18284, maskMove54), (EN.Certificate.SharedKeys.v22147, maskMove80), (EN.Certificate.SharedKeys.v22237, maskMove55), (EN.Certificate.SharedKeys.v22154, maskMove93), (EN.Certificate.SharedKeys.v22244, maskMove56), (EN.Certificate.SharedKeys.v24214, maskMove81), (EN.Certificate.SharedKeys.v24245, maskMove57), (EN.Certificate.SharedKeys.v24463, maskMove100), (EN.Certificate.SharedKeys.v24490, maskMove62), (EN.Certificate.SharedKeys.v24629, maskMove84), (EN.Certificate.SharedKeys.v24656, maskMove63), (EN.Certificate.SharedKeys.v24698, maskMove95), (EN.Certificate.SharedKeys.v24743, maskMove64), (EN.Certificate.SharedKeys.v24788, maskMove85), (EN.Certificate.SharedKeys.v24843, maskMove65), (EN.Certificate.SharedKeys.v24858, maskMove101), (EN.Certificate.SharedKeys.v24875, maskMove70), (EN.Certificate.SharedKeys.v24918, maskMove88), (EN.Certificate.SharedKeys.v24973, maskMove71), (EN.Certificate.SharedKeys.v24922, maskMove97), (EN.Certificate.SharedKeys.v24977, maskMove72), (EN.Certificate.SharedKeys.v25010, maskMove89), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (7834951) 67108864, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39459, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04708, maskMove41), (EN.Certificate.SharedKeys.v16680, maskMove102), (EN.Certificate.SharedKeys.v16780, maskMove50), (EN.Certificate.SharedKeys.v21628, maskMove78), (EN.Certificate.SharedKeys.v21651, maskMove51), (EN.Certificate.SharedKeys.v17980, maskMove92), (EN.Certificate.SharedKeys.v18099, maskMove52), (EN.Certificate.SharedKeys.v21807, maskMove79), (EN.Certificate.SharedKeys.v21876, maskMove53), (EN.Certificate.SharedKeys.v18202, maskMove99), (EN.Certificate.SharedKeys.v18284, maskMove54), (EN.Certificate.SharedKeys.v22147, maskMove80), (EN.Certificate.SharedKeys.v22237, maskMove55), (EN.Certificate.SharedKeys.v22154, maskMove93), (EN.Certificate.SharedKeys.v22244, maskMove56), (EN.Certificate.SharedKeys.v24214, maskMove81), (EN.Certificate.SharedKeys.v24245, maskMove57), (EN.Certificate.SharedKeys.v24468, maskMove103), (EN.Certificate.SharedKeys.v24496, maskMove66), (EN.Certificate.SharedKeys.v24702, maskMove86), (EN.Certificate.SharedKeys.v24747, maskMove67), (EN.Certificate.SharedKeys.v24636, maskMove96), (EN.Certificate.SharedKeys.v24663, maskMove68), (EN.Certificate.SharedKeys.v24792, maskMove87), (EN.Certificate.SharedKeys.v24847, maskMove69), (EN.Certificate.SharedKeys.v24858, maskMove101), (EN.Certificate.SharedKeys.v24875, maskMove70), (EN.Certificate.SharedKeys.v24918, maskMove88), (EN.Certificate.SharedKeys.v24973, maskMove71), (EN.Certificate.SharedKeys.v24922, maskMove97), (EN.Certificate.SharedKeys.v24977, maskMove72), (EN.Certificate.SharedKeys.v25010, maskMove89), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨659, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (555021) 33554432, #[(⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04707, maskMove41), (EN.Certificate.SharedKeys.v17920, maskMove104), (EN.Certificate.SharedKeys.v21756, maskMove58), (EN.Certificate.SharedKeys.v18060, maskMove82), (EN.Certificate.SharedKeys.v21828, maskMove59), (EN.Certificate.SharedKeys.v18075, maskMove94), (EN.Certificate.SharedKeys.v21846, maskMove60), (EN.Certificate.SharedKeys.v18835, maskMove83), (EN.Certificate.SharedKeys.v22490, maskMove61), (EN.Certificate.SharedKeys.v24463, maskMove100), (EN.Certificate.SharedKeys.v24490, maskMove62), (EN.Certificate.SharedKeys.v24629, maskMove84), (EN.Certificate.SharedKeys.v24656, maskMove63), (EN.Certificate.SharedKeys.v24698, maskMove95), (EN.Certificate.SharedKeys.v24743, maskMove64), (EN.Certificate.SharedKeys.v24788, maskMove85), (EN.Certificate.SharedKeys.v24843, maskMove65), (EN.Certificate.SharedKeys.v24468, maskMove103), (EN.Certificate.SharedKeys.v24496, maskMove66), (EN.Certificate.SharedKeys.v24702, maskMove86), (EN.Certificate.SharedKeys.v24747, maskMove67), (EN.Certificate.SharedKeys.v24636, maskMove96), (EN.Certificate.SharedKeys.v24663, maskMove68), (EN.Certificate.SharedKeys.v24792, maskMove87), (EN.Certificate.SharedKeys.v24847, maskMove69), (EN.Certificate.SharedKeys.v24858, maskMove101), (EN.Certificate.SharedKeys.v24875, maskMove70), (EN.Certificate.SharedKeys.v24918, maskMove88), (EN.Certificate.SharedKeys.v24973, maskMove71), (EN.Certificate.SharedKeys.v24922, maskMove97), (EN.Certificate.SharedKeys.v24977, maskMove72), (EN.Certificate.SharedKeys.v25010, maskMove89), (EN.Certificate.SharedKeys.v25048, maskMove73)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00659.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-764217) 16777216, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 3]⟩, -1), (⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00050, maskMove105), (EN.Certificate.SharedKeys.v00196, maskMove106), (EN.Certificate.SharedKeys.v00344, maskMove107), (EN.Certificate.SharedKeys.v00491, maskMove108), (EN.Certificate.SharedKeys.v00612, maskMove109)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (162209) 4194304, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00058, maskMove105), (EN.Certificate.SharedKeys.v00144, maskMove110), (EN.Certificate.SharedKeys.v00330, maskMove111), (EN.Certificate.SharedKeys.v00344, maskMove107), (EN.Certificate.SharedKeys.v00612, maskMove109)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-919501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00053, maskMove105), (EN.Certificate.SharedKeys.v00182, maskMove112), (EN.Certificate.SharedKeys.v00330, maskMove111), (EN.Certificate.SharedKeys.v00491, maskMove108), (EN.Certificate.SharedKeys.v00612, maskMove109)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-924141) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00198, maskMove0), (EN.Certificate.SharedKeys.v00798, maskMove113), (EN.Certificate.SharedKeys.v01153, maskMove114), (EN.Certificate.SharedKeys.v01857, maskMove115), (EN.Certificate.SharedKeys.v02077, maskMove116), (EN.Certificate.SharedKeys.v01346, maskMove3), (EN.Certificate.SharedKeys.v02123, maskMove4), (EN.Certificate.SharedKeys.v02712, maskMove7), (EN.Certificate.SharedKeys.v03042, maskMove8)]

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

end EN.Certificate.ReplayDegreeRows.Rows03888
end
