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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P014
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18771
  destination := 2419
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19795
  destination := 2923
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19827
  destination := 6887
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149843
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150867
  destination := 39527
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150899
  destination := 39655
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543059
  destination := 6829
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544083
  destination := 39527
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544115
  destination := 39655
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674131
  destination := 43878
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675155
  destination := 44006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675187
  destination := 44007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067347
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068371
  destination := 7085
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068403
  destination := 39655
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199443
  destination := 43879
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199475
  destination := 44007
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591635
  destination := 43815
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591667
  destination := 43879
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592659
  destination := 43879
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592691
  destination := 44007
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722707
  destination := 44281
  witness := ⟨#[2, 3, 1, 6, 4, 5, 0], #[6, 2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722739
  destination := 44283
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723731
  destination := 44283
  witness := ⟨#[3, 1, 2, 5, 6, 4, 0], #[6, 1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723763
  destination := 44287
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 133459
  destination := 6821
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134483
  destination := 6829
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657747
  destination := 43814
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658771
  destination := 43878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706323
  destination := 44280
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706355
  destination := 44281
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707347
  destination := 44281
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707379
  destination := 44283
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526675
  destination := 6821
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527699
  destination := 39523
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575251
  destination := 43814
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 3411
  destination := 2419
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1051987
  destination := 6829
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2121491) 67108864, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6887, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04924, maskMove0), (EN.Certificate.SharedKeys.v16238, maskMove1), (EN.Certificate.SharedKeys.v16885, maskMove2), (EN.Certificate.SharedKeys.v16885, maskMove3), (EN.Certificate.SharedKeys.v18379, maskMove4), (EN.Certificate.SharedKeys.v21769, maskMove5), (EN.Certificate.SharedKeys.v21865, maskMove6), (EN.Certificate.SharedKeys.v21865, maskMove7), (EN.Certificate.SharedKeys.v22504, maskMove8), (EN.Certificate.SharedKeys.v18105, maskMove9), (EN.Certificate.SharedKeys.v18851, maskMove10), (EN.Certificate.SharedKeys.v21883, maskMove11), (EN.Certificate.SharedKeys.v22510, maskMove12), (EN.Certificate.SharedKeys.v25753, maskMove13), (EN.Certificate.SharedKeys.v25808, maskMove14), (EN.Certificate.SharedKeys.v26437, maskMove15), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v18105, maskMove17), (EN.Certificate.SharedKeys.v21883, maskMove18), (EN.Certificate.SharedKeys.v18851, maskMove19), (EN.Certificate.SharedKeys.v22510, maskMove20), (EN.Certificate.SharedKeys.v25753, maskMove21), (EN.Certificate.SharedKeys.v26437, maskMove22), (EN.Certificate.SharedKeys.v25808, maskMove23), (EN.Certificate.SharedKeys.v26475, maskMove24), (EN.Certificate.SharedKeys.v25657, maskMove25), (EN.Certificate.SharedKeys.v25814, maskMove26), (EN.Certificate.SharedKeys.v25814, maskMove27), (EN.Certificate.SharedKeys.v26479, maskMove28), (EN.Certificate.SharedKeys.v27330, maskMove29), (EN.Certificate.SharedKeys.v27368, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove31), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5024739) 67108864, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04923, maskMove0), (EN.Certificate.SharedKeys.v17927, maskMove33), (EN.Certificate.SharedKeys.v18089, maskMove34), (EN.Certificate.SharedKeys.v18089, maskMove35), (EN.Certificate.SharedKeys.v18845, maskMove36), (EN.Certificate.SharedKeys.v21769, maskMove5), (EN.Certificate.SharedKeys.v21865, maskMove6), (EN.Certificate.SharedKeys.v21865, maskMove7), (EN.Certificate.SharedKeys.v22504, maskMove8), (EN.Certificate.SharedKeys.v25627, maskMove37), (EN.Certificate.SharedKeys.v25654, maskMove38), (EN.Certificate.SharedKeys.v25746, maskMove39), (EN.Certificate.SharedKeys.v25801, maskMove40), (EN.Certificate.SharedKeys.v25753, maskMove13), (EN.Certificate.SharedKeys.v25808, maskMove14), (EN.Certificate.SharedKeys.v26437, maskMove15), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v25627, maskMove41), (EN.Certificate.SharedKeys.v25746, maskMove42), (EN.Certificate.SharedKeys.v25654, maskMove43), (EN.Certificate.SharedKeys.v25801, maskMove44), (EN.Certificate.SharedKeys.v25753, maskMove21), (EN.Certificate.SharedKeys.v26437, maskMove22), (EN.Certificate.SharedKeys.v25808, maskMove23), (EN.Certificate.SharedKeys.v26475, maskMove24), (EN.Certificate.SharedKeys.v27299, maskMove45), (EN.Certificate.SharedKeys.v27328, maskMove46), (EN.Certificate.SharedKeys.v27328, maskMove47), (EN.Certificate.SharedKeys.v27364, maskMove48), (EN.Certificate.SharedKeys.v27330, maskMove29), (EN.Certificate.SharedKeys.v27368, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove31), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3419831) 33554432, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04922, maskMove49), (EN.Certificate.SharedKeys.v17932, maskMove50), (EN.Certificate.SharedKeys.v18095, maskMove51), (EN.Certificate.SharedKeys.v21774, maskMove52), (EN.Certificate.SharedKeys.v21871, maskMove53), (EN.Certificate.SharedKeys.v18105, maskMove9), (EN.Certificate.SharedKeys.v18851, maskMove10), (EN.Certificate.SharedKeys.v21883, maskMove11), (EN.Certificate.SharedKeys.v22510, maskMove12), (EN.Certificate.SharedKeys.v25627, maskMove37), (EN.Certificate.SharedKeys.v25654, maskMove38), (EN.Certificate.SharedKeys.v25746, maskMove39), (EN.Certificate.SharedKeys.v25801, maskMove40), (EN.Certificate.SharedKeys.v25753, maskMove13), (EN.Certificate.SharedKeys.v25808, maskMove14), (EN.Certificate.SharedKeys.v26437, maskMove15), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v25630, maskMove54), (EN.Certificate.SharedKeys.v25759, maskMove55), (EN.Certificate.SharedKeys.v25759, maskMove56), (EN.Certificate.SharedKeys.v26441, maskMove57), (EN.Certificate.SharedKeys.v25657, maskMove25), (EN.Certificate.SharedKeys.v25814, maskMove26), (EN.Certificate.SharedKeys.v25814, maskMove27), (EN.Certificate.SharedKeys.v26479, maskMove28), (EN.Certificate.SharedKeys.v27299, maskMove45), (EN.Certificate.SharedKeys.v27328, maskMove46), (EN.Certificate.SharedKeys.v27328, maskMove47), (EN.Certificate.SharedKeys.v27364, maskMove48), (EN.Certificate.SharedKeys.v27330, maskMove29), (EN.Certificate.SharedKeys.v27368, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove31), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3419831) 33554432, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04922, maskMove49), (EN.Certificate.SharedKeys.v17932, maskMove50), (EN.Certificate.SharedKeys.v18095, maskMove51), (EN.Certificate.SharedKeys.v21774, maskMove52), (EN.Certificate.SharedKeys.v21871, maskMove53), (EN.Certificate.SharedKeys.v18105, maskMove9), (EN.Certificate.SharedKeys.v18851, maskMove10), (EN.Certificate.SharedKeys.v21883, maskMove11), (EN.Certificate.SharedKeys.v22510, maskMove12), (EN.Certificate.SharedKeys.v25627, maskMove37), (EN.Certificate.SharedKeys.v25654, maskMove38), (EN.Certificate.SharedKeys.v25746, maskMove39), (EN.Certificate.SharedKeys.v25801, maskMove40), (EN.Certificate.SharedKeys.v25753, maskMove13), (EN.Certificate.SharedKeys.v25808, maskMove14), (EN.Certificate.SharedKeys.v26437, maskMove15), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v25630, maskMove54), (EN.Certificate.SharedKeys.v25759, maskMove55), (EN.Certificate.SharedKeys.v25759, maskMove56), (EN.Certificate.SharedKeys.v26441, maskMove57), (EN.Certificate.SharedKeys.v25657, maskMove25), (EN.Certificate.SharedKeys.v25814, maskMove26), (EN.Certificate.SharedKeys.v25814, maskMove27), (EN.Certificate.SharedKeys.v26479, maskMove28), (EN.Certificate.SharedKeys.v27299, maskMove45), (EN.Certificate.SharedKeys.v27328, maskMove46), (EN.Certificate.SharedKeys.v27328, maskMove47), (EN.Certificate.SharedKeys.v27364, maskMove48), (EN.Certificate.SharedKeys.v27330, maskMove29), (EN.Certificate.SharedKeys.v27368, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove31), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2377721) 67108864, #[(⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00417, maskMove58), (EN.Certificate.SharedKeys.v00951, maskMove59), (EN.Certificate.SharedKeys.v01629, maskMove60), (EN.Certificate.SharedKeys.v01629, maskMove61), (EN.Certificate.SharedKeys.v02367, maskMove62), (EN.Certificate.SharedKeys.v02426, maskMove63), (EN.Certificate.SharedKeys.v02935, maskMove64), (EN.Certificate.SharedKeys.v02935, maskMove65), (EN.Certificate.SharedKeys.v03470, maskMove66)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-352485) 33554432, #[(⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00410, maskMove67), (EN.Certificate.SharedKeys.v01251, maskMove68), (EN.Certificate.SharedKeys.v01629, maskMove60), (EN.Certificate.SharedKeys.v02159, maskMove69), (EN.Certificate.SharedKeys.v02367, maskMove62), (EN.Certificate.SharedKeys.v02631, maskMove70), (EN.Certificate.SharedKeys.v02935, maskMove64), (EN.Certificate.SharedKeys.v03224, maskMove71), (EN.Certificate.SharedKeys.v03470, maskMove66)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-352485) 33554432, #[(⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2299351) 33554432, #[(⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00409, maskMove58), (EN.Certificate.SharedKeys.v01838, maskMove72), (EN.Certificate.SharedKeys.v02426, maskMove63), (EN.Certificate.SharedKeys.v02631, maskMove70), (EN.Certificate.SharedKeys.v02935, maskMove64), (EN.Certificate.SharedKeys.v02631, maskMove73), (EN.Certificate.SharedKeys.v02935, maskMove65), (EN.Certificate.SharedKeys.v03224, maskMove71), (EN.Certificate.SharedKeys.v03470, maskMove66)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-80143) 8388608, #[(⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01256, maskMove74), (EN.Certificate.SharedKeys.v04027, maskMove75), (EN.Certificate.SharedKeys.v04311, maskMove76), (EN.Certificate.SharedKeys.v05343, maskMove77), (EN.Certificate.SharedKeys.v05951, maskMove78), (EN.Certificate.SharedKeys.v05618, maskMove79), (EN.Certificate.SharedKeys.v06552, maskMove80), (EN.Certificate.SharedKeys.v08421, maskMove81), (EN.Certificate.SharedKeys.v09005, maskMove82), (EN.Certificate.SharedKeys.v06164, maskMove83), (EN.Certificate.SharedKeys.v06615, maskMove84), (EN.Certificate.SharedKeys.v08869, maskMove85), (EN.Certificate.SharedKeys.v09078, maskMove86), (EN.Certificate.SharedKeys.v09667, maskMove87), (EN.Certificate.SharedKeys.v10248, maskMove88), (EN.Certificate.SharedKeys.v10687, maskMove89), (EN.Certificate.SharedKeys.v10920, maskMove90)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-512695) 16777216, #[(⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01247, maskMove74), (EN.Certificate.SharedKeys.v04929, maskMove91), (EN.Certificate.SharedKeys.v05343, maskMove77), (EN.Certificate.SharedKeys.v05392, maskMove92), (EN.Certificate.SharedKeys.v05951, maskMove78), (EN.Certificate.SharedKeys.v08277, maskMove93), (EN.Certificate.SharedKeys.v08421, maskMove81), (EN.Certificate.SharedKeys.v08764, maskMove94), (EN.Certificate.SharedKeys.v09005, maskMove82), (EN.Certificate.SharedKeys.v08316, maskMove95), (EN.Certificate.SharedKeys.v08869, maskMove85), (EN.Certificate.SharedKeys.v08468, maskMove96), (EN.Certificate.SharedKeys.v09078, maskMove86), (EN.Certificate.SharedKeys.v10402, maskMove97), (EN.Certificate.SharedKeys.v10687, maskMove89), (EN.Certificate.SharedKeys.v10722, maskMove98), (EN.Certificate.SharedKeys.v10920, maskMove90)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1679181) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01251, maskMove74), (EN.Certificate.SharedKeys.v04065, maskMove99), (EN.Certificate.SharedKeys.v04311, maskMove76), (EN.Certificate.SharedKeys.v05392, maskMove92), (EN.Certificate.SharedKeys.v05951, maskMove78), (EN.Certificate.SharedKeys.v06139, maskMove100), (EN.Certificate.SharedKeys.v06552, maskMove80), (EN.Certificate.SharedKeys.v08764, maskMove94), (EN.Certificate.SharedKeys.v09005, maskMove82), (EN.Certificate.SharedKeys.v05646, maskMove101), (EN.Certificate.SharedKeys.v06615, maskMove84), (EN.Certificate.SharedKeys.v08468, maskMove96), (EN.Certificate.SharedKeys.v09078, maskMove86), (EN.Certificate.SharedKeys.v09707, maskMove102), (EN.Certificate.SharedKeys.v10248, maskMove88), (EN.Certificate.SharedKeys.v10722, maskMove98), (EN.Certificate.SharedKeys.v10920, maskMove90)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1134609) 33554432, #[(⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01246, maskMove74), (EN.Certificate.SharedKeys.v05146, maskMove103), (EN.Certificate.SharedKeys.v05618, maskMove79), (EN.Certificate.SharedKeys.v06139, maskMove100), (EN.Certificate.SharedKeys.v06552, maskMove80), (EN.Certificate.SharedKeys.v08277, maskMove93), (EN.Certificate.SharedKeys.v08421, maskMove81), (EN.Certificate.SharedKeys.v08764, maskMove94), (EN.Certificate.SharedKeys.v09005, maskMove82), (EN.Certificate.SharedKeys.v09535, maskMove104), (EN.Certificate.SharedKeys.v09667, maskMove87), (EN.Certificate.SharedKeys.v09707, maskMove102), (EN.Certificate.SharedKeys.v10248, maskMove88), (EN.Certificate.SharedKeys.v10402, maskMove97), (EN.Certificate.SharedKeys.v10687, maskMove89), (EN.Certificate.SharedKeys.v10722, maskMove98), (EN.Certificate.SharedKeys.v10920, maskMove90)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3634931) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01245, maskMove74), (EN.Certificate.SharedKeys.v05174, maskMove105), (EN.Certificate.SharedKeys.v06164, maskMove83), (EN.Certificate.SharedKeys.v05646, maskMove101), (EN.Certificate.SharedKeys.v06615, maskMove84), (EN.Certificate.SharedKeys.v08316, maskMove95), (EN.Certificate.SharedKeys.v08869, maskMove85), (EN.Certificate.SharedKeys.v08468, maskMove96), (EN.Certificate.SharedKeys.v09078, maskMove86), (EN.Certificate.SharedKeys.v09535, maskMove104), (EN.Certificate.SharedKeys.v09667, maskMove87), (EN.Certificate.SharedKeys.v09707, maskMove102), (EN.Certificate.SharedKeys.v10248, maskMove88), (EN.Certificate.SharedKeys.v10402, maskMove97), (EN.Certificate.SharedKeys.v10687, maskMove89), (EN.Certificate.SharedKeys.v10722, maskMove98), (EN.Certificate.SharedKeys.v10920, maskMove90)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-39529) 2097152, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04930, maskMove106), (EN.Certificate.SharedKeys.v16236, maskMove107), (EN.Certificate.SharedKeys.v16892, maskMove108), (EN.Certificate.SharedKeys.v16892, maskMove2), (EN.Certificate.SharedKeys.v18384, maskMove4), (EN.Certificate.SharedKeys.v18104, maskMove34), (EN.Certificate.SharedKeys.v18854, maskMove36), (EN.Certificate.SharedKeys.v21882, maskMove6), (EN.Certificate.SharedKeys.v22514, maskMove8), (EN.Certificate.SharedKeys.v18104, maskMove51), (EN.Certificate.SharedKeys.v21882, maskMove53), (EN.Certificate.SharedKeys.v18854, maskMove10), (EN.Certificate.SharedKeys.v22514, maskMove12), (EN.Certificate.SharedKeys.v25655, maskMove38), (EN.Certificate.SharedKeys.v25810, maskMove40), (EN.Certificate.SharedKeys.v25810, maskMove14), (EN.Certificate.SharedKeys.v26476, maskMove16), (EN.Certificate.SharedKeys.v21781, maskMove109), (EN.Certificate.SharedKeys.v21900, maskMove110), (EN.Certificate.SharedKeys.v21900, maskMove18), (EN.Certificate.SharedKeys.v22520, maskMove20), (EN.Certificate.SharedKeys.v25780, maskMove42), (EN.Certificate.SharedKeys.v25835, maskMove44), (EN.Certificate.SharedKeys.v26457, maskMove22), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v25780, maskMove55), (EN.Certificate.SharedKeys.v26457, maskMove57), (EN.Certificate.SharedKeys.v25835, maskMove26), (EN.Certificate.SharedKeys.v26495, maskMove28), (EN.Certificate.SharedKeys.v27329, maskMove46), (EN.Certificate.SharedKeys.v27370, maskMove48), (EN.Certificate.SharedKeys.v27370, maskMove30), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-591427) 16777216, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04929, maskMove106), (EN.Certificate.SharedKeys.v16242, maskMove111), (EN.Certificate.SharedKeys.v16892, maskMove108), (EN.Certificate.SharedKeys.v16895, maskMove3), (EN.Certificate.SharedKeys.v18384, maskMove4), (EN.Certificate.SharedKeys.v18113, maskMove35), (EN.Certificate.SharedKeys.v18854, maskMove36), (EN.Certificate.SharedKeys.v21893, maskMove7), (EN.Certificate.SharedKeys.v22514, maskMove8), (EN.Certificate.SharedKeys.v21777, maskMove52), (EN.Certificate.SharedKeys.v21882, maskMove53), (EN.Certificate.SharedKeys.v21893, maskMove11), (EN.Certificate.SharedKeys.v22514, maskMove12), (EN.Certificate.SharedKeys.v25755, maskMove39), (EN.Certificate.SharedKeys.v25810, maskMove40), (EN.Certificate.SharedKeys.v26438, maskMove15), (EN.Certificate.SharedKeys.v26476, maskMove16), (EN.Certificate.SharedKeys.v18116, maskMove112), (EN.Certificate.SharedKeys.v21900, maskMove110), (EN.Certificate.SharedKeys.v18857, maskMove19), (EN.Certificate.SharedKeys.v22520, maskMove20), (EN.Certificate.SharedKeys.v25666, maskMove43), (EN.Certificate.SharedKeys.v25835, maskMove44), (EN.Certificate.SharedKeys.v25837, maskMove23), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v25782, maskMove56), (EN.Certificate.SharedKeys.v26457, maskMove57), (EN.Certificate.SharedKeys.v25837, maskMove27), (EN.Certificate.SharedKeys.v26495, maskMove28), (EN.Certificate.SharedKeys.v27334, maskMove47), (EN.Certificate.SharedKeys.v27370, maskMove48), (EN.Certificate.SharedKeys.v27373, maskMove31), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-591427) 16777216, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04929, maskMove106), (EN.Certificate.SharedKeys.v16242, maskMove111), (EN.Certificate.SharedKeys.v16892, maskMove108), (EN.Certificate.SharedKeys.v16895, maskMove3), (EN.Certificate.SharedKeys.v18384, maskMove4), (EN.Certificate.SharedKeys.v18113, maskMove35), (EN.Certificate.SharedKeys.v18854, maskMove36), (EN.Certificate.SharedKeys.v21893, maskMove7), (EN.Certificate.SharedKeys.v22514, maskMove8), (EN.Certificate.SharedKeys.v21777, maskMove52), (EN.Certificate.SharedKeys.v21882, maskMove53), (EN.Certificate.SharedKeys.v21893, maskMove11), (EN.Certificate.SharedKeys.v22514, maskMove12), (EN.Certificate.SharedKeys.v25755, maskMove39), (EN.Certificate.SharedKeys.v25810, maskMove40), (EN.Certificate.SharedKeys.v26438, maskMove15), (EN.Certificate.SharedKeys.v26476, maskMove16), (EN.Certificate.SharedKeys.v18116, maskMove112), (EN.Certificate.SharedKeys.v21900, maskMove110), (EN.Certificate.SharedKeys.v18857, maskMove19), (EN.Certificate.SharedKeys.v22520, maskMove20), (EN.Certificate.SharedKeys.v25666, maskMove43), (EN.Certificate.SharedKeys.v25835, maskMove44), (EN.Certificate.SharedKeys.v25837, maskMove23), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v25782, maskMove56), (EN.Certificate.SharedKeys.v26457, maskMove57), (EN.Certificate.SharedKeys.v25837, maskMove27), (EN.Certificate.SharedKeys.v26495, maskMove28), (EN.Certificate.SharedKeys.v27334, maskMove47), (EN.Certificate.SharedKeys.v27370, maskMove48), (EN.Certificate.SharedKeys.v27373, maskMove31), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133459
  destination := 6821
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134483
  destination := 6829
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149843
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150867
  destination := 39527
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150899
  destination := 39655
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657747
  destination := 43814
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658771
  destination := 43878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674131
  destination := 43878
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675155
  destination := 44006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675187
  destination := 44007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199443
  destination := 43879
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199475
  destination := 44007
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706323
  destination := 44280
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706355
  destination := 44281
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707347
  destination := 44281
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707379
  destination := 44283
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722707
  destination := 44281
  witness := ⟨#[2, 3, 1, 6, 4, 5, 0], #[6, 2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722739
  destination := 44283
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723731
  destination := 44283
  witness := ⟨#[3, 1, 2, 5, 6, 4, 0], #[6, 1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723763
  destination := 44287
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050963
  destination := 6821
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051987
  destination := 6829
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067347
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068371
  destination := 7085
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068403
  destination := 39655
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575251
  destination := 43814
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591635
  destination := 43815
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591667
  destination := 43879
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592659
  destination := 43879
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592691
  destination := 44007
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19827
  destination := 6887
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544115
  destination := 39655
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 18771
  destination := 2419
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 19795
  destination := 2923
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 543059
  destination := 6829
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544083
  destination := 39527
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526675
  destination := 6821
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 527699
  destination := 39523
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[1, 0], #[1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (716293) 33554432, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04928, maskMove0), (EN.Certificate.SharedKeys.v17935, maskMove1), (EN.Certificate.SharedKeys.v18104, maskMove2), (EN.Certificate.SharedKeys.v18113, maskMove3), (EN.Certificate.SharedKeys.v18854, maskMove4), (EN.Certificate.SharedKeys.v21777, maskMove5), (EN.Certificate.SharedKeys.v21882, maskMove6), (EN.Certificate.SharedKeys.v21893, maskMove7), (EN.Certificate.SharedKeys.v22514, maskMove8), (EN.Certificate.SharedKeys.v25628, maskMove9), (EN.Certificate.SharedKeys.v25655, maskMove10), (EN.Certificate.SharedKeys.v25755, maskMove11), (EN.Certificate.SharedKeys.v25810, maskMove12), (EN.Certificate.SharedKeys.v25755, maskMove13), (EN.Certificate.SharedKeys.v25810, maskMove14), (EN.Certificate.SharedKeys.v26438, maskMove15), (EN.Certificate.SharedKeys.v26476, maskMove16), (EN.Certificate.SharedKeys.v25639, maskMove17), (EN.Certificate.SharedKeys.v25780, maskMove18), (EN.Certificate.SharedKeys.v25666, maskMove19), (EN.Certificate.SharedKeys.v25835, maskMove20), (EN.Certificate.SharedKeys.v25782, maskMove21), (EN.Certificate.SharedKeys.v26457, maskMove22), (EN.Certificate.SharedKeys.v25837, maskMove23), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v27300, maskMove25), (EN.Certificate.SharedKeys.v27329, maskMove26), (EN.Certificate.SharedKeys.v27334, maskMove27), (EN.Certificate.SharedKeys.v27370, maskMove28), (EN.Certificate.SharedKeys.v27334, maskMove29), (EN.Certificate.SharedKeys.v27370, maskMove30), (EN.Certificate.SharedKeys.v27373, maskMove31), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (716293) 33554432, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04928, maskMove0), (EN.Certificate.SharedKeys.v17935, maskMove1), (EN.Certificate.SharedKeys.v18104, maskMove2), (EN.Certificate.SharedKeys.v18113, maskMove3), (EN.Certificate.SharedKeys.v18854, maskMove4), (EN.Certificate.SharedKeys.v21777, maskMove5), (EN.Certificate.SharedKeys.v21882, maskMove6), (EN.Certificate.SharedKeys.v21893, maskMove7), (EN.Certificate.SharedKeys.v22514, maskMove8), (EN.Certificate.SharedKeys.v25628, maskMove9), (EN.Certificate.SharedKeys.v25655, maskMove10), (EN.Certificate.SharedKeys.v25755, maskMove11), (EN.Certificate.SharedKeys.v25810, maskMove12), (EN.Certificate.SharedKeys.v25755, maskMove13), (EN.Certificate.SharedKeys.v25810, maskMove14), (EN.Certificate.SharedKeys.v26438, maskMove15), (EN.Certificate.SharedKeys.v26476, maskMove16), (EN.Certificate.SharedKeys.v25639, maskMove17), (EN.Certificate.SharedKeys.v25780, maskMove18), (EN.Certificate.SharedKeys.v25666, maskMove19), (EN.Certificate.SharedKeys.v25835, maskMove20), (EN.Certificate.SharedKeys.v25782, maskMove21), (EN.Certificate.SharedKeys.v26457, maskMove22), (EN.Certificate.SharedKeys.v25837, maskMove23), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v27300, maskMove25), (EN.Certificate.SharedKeys.v27329, maskMove26), (EN.Certificate.SharedKeys.v27334, maskMove27), (EN.Certificate.SharedKeys.v27370, maskMove28), (EN.Certificate.SharedKeys.v27334, maskMove29), (EN.Certificate.SharedKeys.v27370, maskMove30), (EN.Certificate.SharedKeys.v27373, maskMove31), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-560163) 16777216, #[(⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04927, maskMove0), (EN.Certificate.SharedKeys.v17939, maskMove33), (EN.Certificate.SharedKeys.v21781, maskMove34), (EN.Certificate.SharedKeys.v18116, maskMove35), (EN.Certificate.SharedKeys.v21900, maskMove36), (EN.Certificate.SharedKeys.v18116, maskMove37), (EN.Certificate.SharedKeys.v21900, maskMove38), (EN.Certificate.SharedKeys.v18857, maskMove39), (EN.Certificate.SharedKeys.v22520, maskMove40), (EN.Certificate.SharedKeys.v25639, maskMove17), (EN.Certificate.SharedKeys.v25780, maskMove18), (EN.Certificate.SharedKeys.v25666, maskMove19), (EN.Certificate.SharedKeys.v25835, maskMove20), (EN.Certificate.SharedKeys.v25782, maskMove21), (EN.Certificate.SharedKeys.v26457, maskMove22), (EN.Certificate.SharedKeys.v25837, maskMove23), (EN.Certificate.SharedKeys.v26495, maskMove24), (EN.Certificate.SharedKeys.v25639, maskMove41), (EN.Certificate.SharedKeys.v25780, maskMove42), (EN.Certificate.SharedKeys.v25782, maskMove43), (EN.Certificate.SharedKeys.v26457, maskMove44), (EN.Certificate.SharedKeys.v25666, maskMove45), (EN.Certificate.SharedKeys.v25835, maskMove46), (EN.Certificate.SharedKeys.v25837, maskMove47), (EN.Certificate.SharedKeys.v26495, maskMove48), (EN.Certificate.SharedKeys.v27300, maskMove25), (EN.Certificate.SharedKeys.v27329, maskMove26), (EN.Certificate.SharedKeys.v27334, maskMove27), (EN.Certificate.SharedKeys.v27370, maskMove28), (EN.Certificate.SharedKeys.v27334, maskMove29), (EN.Certificate.SharedKeys.v27370, maskMove30), (EN.Certificate.SharedKeys.v27373, maskMove31), (EN.Certificate.SharedKeys.v27392, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (60387) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01269, maskMove49), (EN.Certificate.SharedKeys.v04047, maskMove50), (EN.Certificate.SharedKeys.v04316, maskMove51), (EN.Certificate.SharedKeys.v05357, maskMove52), (EN.Certificate.SharedKeys.v05956, maskMove53), (EN.Certificate.SharedKeys.v05625, maskMove54), (EN.Certificate.SharedKeys.v06566, maskMove55), (EN.Certificate.SharedKeys.v08434, maskMove56), (EN.Certificate.SharedKeys.v09024, maskMove57), (EN.Certificate.SharedKeys.v06145, maskMove58), (EN.Certificate.SharedKeys.v06566, maskMove59), (EN.Certificate.SharedKeys.v08785, maskMove60), (EN.Certificate.SharedKeys.v09024, maskMove61), (EN.Certificate.SharedKeys.v09679, maskMove62), (EN.Certificate.SharedKeys.v10260, maskMove63), (EN.Certificate.SharedKeys.v10701, maskMove64), (EN.Certificate.SharedKeys.v10926, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (60387) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01269, maskMove49), (EN.Certificate.SharedKeys.v04047, maskMove50), (EN.Certificate.SharedKeys.v04316, maskMove51), (EN.Certificate.SharedKeys.v05357, maskMove52), (EN.Certificate.SharedKeys.v05956, maskMove53), (EN.Certificate.SharedKeys.v05625, maskMove54), (EN.Certificate.SharedKeys.v06566, maskMove55), (EN.Certificate.SharedKeys.v08434, maskMove56), (EN.Certificate.SharedKeys.v09024, maskMove57), (EN.Certificate.SharedKeys.v06145, maskMove58), (EN.Certificate.SharedKeys.v06566, maskMove59), (EN.Certificate.SharedKeys.v08785, maskMove60), (EN.Certificate.SharedKeys.v09024, maskMove61), (EN.Certificate.SharedKeys.v09679, maskMove62), (EN.Certificate.SharedKeys.v10260, maskMove63), (EN.Certificate.SharedKeys.v10701, maskMove64), (EN.Certificate.SharedKeys.v10926, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-10333443) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1916, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01265, maskMove49), (EN.Certificate.SharedKeys.v04934, maskMove66), (EN.Certificate.SharedKeys.v05357, maskMove52), (EN.Certificate.SharedKeys.v05357, maskMove67), (EN.Certificate.SharedKeys.v05956, maskMove53), (EN.Certificate.SharedKeys.v08287, maskMove68), (EN.Certificate.SharedKeys.v08434, maskMove56), (EN.Certificate.SharedKeys.v08785, maskMove69), (EN.Certificate.SharedKeys.v09024, maskMove57), (EN.Certificate.SharedKeys.v08287, maskMove70), (EN.Certificate.SharedKeys.v08785, maskMove60), (EN.Certificate.SharedKeys.v08434, maskMove71), (EN.Certificate.SharedKeys.v09024, maskMove61), (EN.Certificate.SharedKeys.v10408, maskMove72), (EN.Certificate.SharedKeys.v10701, maskMove64), (EN.Certificate.SharedKeys.v10701, maskMove73), (EN.Certificate.SharedKeys.v10926, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-240265) 4194304, #[(⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01264, maskMove49), (EN.Certificate.SharedKeys.v05153, maskMove74), (EN.Certificate.SharedKeys.v05625, maskMove54), (EN.Certificate.SharedKeys.v06145, maskMove75), (EN.Certificate.SharedKeys.v06566, maskMove55), (EN.Certificate.SharedKeys.v08287, maskMove68), (EN.Certificate.SharedKeys.v08434, maskMove56), (EN.Certificate.SharedKeys.v08785, maskMove69), (EN.Certificate.SharedKeys.v09024, maskMove57), (EN.Certificate.SharedKeys.v09549, maskMove76), (EN.Certificate.SharedKeys.v09679, maskMove62), (EN.Certificate.SharedKeys.v09679, maskMove77), (EN.Certificate.SharedKeys.v10260, maskMove63), (EN.Certificate.SharedKeys.v10408, maskMove72), (EN.Certificate.SharedKeys.v10701, maskMove64), (EN.Certificate.SharedKeys.v10701, maskMove73), (EN.Certificate.SharedKeys.v10926, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-240265) 4194304, #[(⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01264, maskMove49), (EN.Certificate.SharedKeys.v05153, maskMove74), (EN.Certificate.SharedKeys.v05625, maskMove54), (EN.Certificate.SharedKeys.v06145, maskMove75), (EN.Certificate.SharedKeys.v06566, maskMove55), (EN.Certificate.SharedKeys.v08287, maskMove68), (EN.Certificate.SharedKeys.v08434, maskMove56), (EN.Certificate.SharedKeys.v08785, maskMove69), (EN.Certificate.SharedKeys.v09024, maskMove57), (EN.Certificate.SharedKeys.v09549, maskMove76), (EN.Certificate.SharedKeys.v09679, maskMove62), (EN.Certificate.SharedKeys.v09679, maskMove77), (EN.Certificate.SharedKeys.v10260, maskMove63), (EN.Certificate.SharedKeys.v10408, maskMove72), (EN.Certificate.SharedKeys.v10701, maskMove64), (EN.Certificate.SharedKeys.v10701, maskMove73), (EN.Certificate.SharedKeys.v10926, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2066235) 67108864, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04935, maskMove78), (EN.Certificate.SharedKeys.v16239, maskMove79), (EN.Certificate.SharedKeys.v16893, maskMove80), (EN.Certificate.SharedKeys.v16894, maskMove81), (EN.Certificate.SharedKeys.v18385, maskMove82), (EN.Certificate.SharedKeys.v18106, maskMove2), (EN.Certificate.SharedKeys.v18855, maskMove4), (EN.Certificate.SharedKeys.v21884, maskMove6), (EN.Certificate.SharedKeys.v22515, maskMove8), (EN.Certificate.SharedKeys.v18107, maskMove83), (EN.Certificate.SharedKeys.v21886, maskMove84), (EN.Certificate.SharedKeys.v18856, maskMove85), (EN.Certificate.SharedKeys.v22517, maskMove86), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25815, maskMove12), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v21779, maskMove34), (EN.Certificate.SharedKeys.v21886, maskMove36), (EN.Certificate.SharedKeys.v21895, maskMove38), (EN.Certificate.SharedKeys.v22517, maskMove40), (EN.Certificate.SharedKeys.v25760, maskMove18), (EN.Certificate.SharedKeys.v25815, maskMove20), (EN.Certificate.SharedKeys.v26442, maskMove22), (EN.Certificate.SharedKeys.v26480, maskMove24), (EN.Certificate.SharedKeys.v25781, maskMove42), (EN.Certificate.SharedKeys.v26458, maskMove44), (EN.Certificate.SharedKeys.v25836, maskMove46), (EN.Certificate.SharedKeys.v26496, maskMove48), (EN.Certificate.SharedKeys.v27331, maskMove26), (EN.Certificate.SharedKeys.v27371, maskMove28), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2066235) 67108864, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04935, maskMove78), (EN.Certificate.SharedKeys.v16239, maskMove79), (EN.Certificate.SharedKeys.v16893, maskMove80), (EN.Certificate.SharedKeys.v16894, maskMove81), (EN.Certificate.SharedKeys.v18385, maskMove82), (EN.Certificate.SharedKeys.v18106, maskMove2), (EN.Certificate.SharedKeys.v18855, maskMove4), (EN.Certificate.SharedKeys.v21884, maskMove6), (EN.Certificate.SharedKeys.v22515, maskMove8), (EN.Certificate.SharedKeys.v18107, maskMove83), (EN.Certificate.SharedKeys.v21886, maskMove84), (EN.Certificate.SharedKeys.v18856, maskMove85), (EN.Certificate.SharedKeys.v22517, maskMove86), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25815, maskMove12), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v21779, maskMove34), (EN.Certificate.SharedKeys.v21886, maskMove36), (EN.Certificate.SharedKeys.v21895, maskMove38), (EN.Certificate.SharedKeys.v22517, maskMove40), (EN.Certificate.SharedKeys.v25760, maskMove18), (EN.Certificate.SharedKeys.v25815, maskMove20), (EN.Certificate.SharedKeys.v26442, maskMove22), (EN.Certificate.SharedKeys.v26480, maskMove24), (EN.Certificate.SharedKeys.v25781, maskMove42), (EN.Certificate.SharedKeys.v26458, maskMove44), (EN.Certificate.SharedKeys.v25836, maskMove46), (EN.Certificate.SharedKeys.v26496, maskMove48), (EN.Certificate.SharedKeys.v27331, maskMove26), (EN.Certificate.SharedKeys.v27371, maskMove28), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1627985) 67108864, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04934, maskMove87), (EN.Certificate.SharedKeys.v16243, maskMove88), (EN.Certificate.SharedKeys.v16894, maskMove81), (EN.Certificate.SharedKeys.v16894, maskMove89), (EN.Certificate.SharedKeys.v18385, maskMove82), (EN.Certificate.SharedKeys.v21778, maskMove5), (EN.Certificate.SharedKeys.v21884, maskMove6), (EN.Certificate.SharedKeys.v21884, maskMove7), (EN.Certificate.SharedKeys.v22515, maskMove8), (EN.Certificate.SharedKeys.v18114, maskMove90), (EN.Certificate.SharedKeys.v18856, maskMove85), (EN.Certificate.SharedKeys.v21895, maskMove91), (EN.Certificate.SharedKeys.v22517, maskMove86), (EN.Certificate.SharedKeys.v25761, maskMove13), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26442, maskMove15), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v18114, maskMove37), (EN.Certificate.SharedKeys.v21895, maskMove38), (EN.Certificate.SharedKeys.v18856, maskMove39), (EN.Certificate.SharedKeys.v22517, maskMove40), (EN.Certificate.SharedKeys.v25761, maskMove21), (EN.Certificate.SharedKeys.v26442, maskMove22), (EN.Certificate.SharedKeys.v25816, maskMove23), (EN.Certificate.SharedKeys.v26480, maskMove24), (EN.Certificate.SharedKeys.v25667, maskMove45), (EN.Certificate.SharedKeys.v25836, maskMove46), (EN.Certificate.SharedKeys.v25836, maskMove47), (EN.Certificate.SharedKeys.v26496, maskMove48), (EN.Certificate.SharedKeys.v27335, maskMove29), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27372, maskMove31), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2288605) 16777216, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04933, maskMove87), (EN.Certificate.SharedKeys.v17936, maskMove1), (EN.Certificate.SharedKeys.v18106, maskMove2), (EN.Certificate.SharedKeys.v18106, maskMove3), (EN.Certificate.SharedKeys.v18855, maskMove4), (EN.Certificate.SharedKeys.v21778, maskMove5), (EN.Certificate.SharedKeys.v21884, maskMove6), (EN.Certificate.SharedKeys.v21884, maskMove7), (EN.Certificate.SharedKeys.v22515, maskMove8), (EN.Certificate.SharedKeys.v25631, maskMove9), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25760, maskMove11), (EN.Certificate.SharedKeys.v25815, maskMove12), (EN.Certificate.SharedKeys.v25761, maskMove13), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26442, maskMove15), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v25631, maskMove17), (EN.Certificate.SharedKeys.v25760, maskMove18), (EN.Certificate.SharedKeys.v25658, maskMove19), (EN.Certificate.SharedKeys.v25815, maskMove20), (EN.Certificate.SharedKeys.v25761, maskMove21), (EN.Certificate.SharedKeys.v26442, maskMove22), (EN.Certificate.SharedKeys.v25816, maskMove23), (EN.Certificate.SharedKeys.v26480, maskMove24), (EN.Certificate.SharedKeys.v27301, maskMove25), (EN.Certificate.SharedKeys.v27331, maskMove26), (EN.Certificate.SharedKeys.v27331, maskMove27), (EN.Certificate.SharedKeys.v27371, maskMove28), (EN.Certificate.SharedKeys.v27335, maskMove29), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27372, maskMove31), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-6256483) 67108864, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04932, maskMove78), (EN.Certificate.SharedKeys.v17937, maskMove92), (EN.Certificate.SharedKeys.v18107, maskMove83), (EN.Certificate.SharedKeys.v21779, maskMove93), (EN.Certificate.SharedKeys.v21886, maskMove84), (EN.Certificate.SharedKeys.v18114, maskMove90), (EN.Certificate.SharedKeys.v18856, maskMove85), (EN.Certificate.SharedKeys.v21895, maskMove91), (EN.Certificate.SharedKeys.v22517, maskMove86), (EN.Certificate.SharedKeys.v25631, maskMove9), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25760, maskMove11), (EN.Certificate.SharedKeys.v25815, maskMove12), (EN.Certificate.SharedKeys.v25761, maskMove13), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26442, maskMove15), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v25640, maskMove41), (EN.Certificate.SharedKeys.v25781, maskMove42), (EN.Certificate.SharedKeys.v25781, maskMove43), (EN.Certificate.SharedKeys.v26458, maskMove44), (EN.Certificate.SharedKeys.v25667, maskMove45), (EN.Certificate.SharedKeys.v25836, maskMove46), (EN.Certificate.SharedKeys.v25836, maskMove47), (EN.Certificate.SharedKeys.v26496, maskMove48), (EN.Certificate.SharedKeys.v27301, maskMove25), (EN.Certificate.SharedKeys.v27331, maskMove26), (EN.Certificate.SharedKeys.v27331, maskMove27), (EN.Certificate.SharedKeys.v27371, maskMove28), (EN.Certificate.SharedKeys.v27335, maskMove29), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27372, maskMove31), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-6256483) 67108864, #[(⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04932, maskMove78), (EN.Certificate.SharedKeys.v17937, maskMove92), (EN.Certificate.SharedKeys.v18107, maskMove83), (EN.Certificate.SharedKeys.v21779, maskMove93), (EN.Certificate.SharedKeys.v21886, maskMove84), (EN.Certificate.SharedKeys.v18114, maskMove90), (EN.Certificate.SharedKeys.v18856, maskMove85), (EN.Certificate.SharedKeys.v21895, maskMove91), (EN.Certificate.SharedKeys.v22517, maskMove86), (EN.Certificate.SharedKeys.v25631, maskMove9), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25760, maskMove11), (EN.Certificate.SharedKeys.v25815, maskMove12), (EN.Certificate.SharedKeys.v25761, maskMove13), (EN.Certificate.SharedKeys.v25816, maskMove14), (EN.Certificate.SharedKeys.v26442, maskMove15), (EN.Certificate.SharedKeys.v26480, maskMove16), (EN.Certificate.SharedKeys.v25640, maskMove41), (EN.Certificate.SharedKeys.v25781, maskMove42), (EN.Certificate.SharedKeys.v25781, maskMove43), (EN.Certificate.SharedKeys.v26458, maskMove44), (EN.Certificate.SharedKeys.v25667, maskMove45), (EN.Certificate.SharedKeys.v25836, maskMove46), (EN.Certificate.SharedKeys.v25836, maskMove47), (EN.Certificate.SharedKeys.v26496, maskMove48), (EN.Certificate.SharedKeys.v27301, maskMove25), (EN.Certificate.SharedKeys.v27331, maskMove26), (EN.Certificate.SharedKeys.v27331, maskMove27), (EN.Certificate.SharedKeys.v27371, maskMove28), (EN.Certificate.SharedKeys.v27335, maskMove29), (EN.Certificate.SharedKeys.v27372, maskMove30), (EN.Certificate.SharedKeys.v27372, maskMove31), (EN.Certificate.SharedKeys.v27393, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, maskMove94), (EN.Certificate.SharedKeys.v00031, maskMove95), (EN.Certificate.SharedKeys.v00084, maskMove96)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04512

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
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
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
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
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
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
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
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1258231) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00022, maskMove0), (EN.Certificate.SharedKeys.v00168, maskMove1), (EN.Certificate.SharedKeys.v00280, maskMove2), (EN.Certificate.SharedKeys.v00475, maskMove3), (EN.Certificate.SharedKeys.v00580, maskMove4)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-670729) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00019, maskMove0), (EN.Certificate.SharedKeys.v00226, maskMove5), (EN.Certificate.SharedKeys.v00403, maskMove6), (EN.Certificate.SharedKeys.v00475, maskMove3), (EN.Certificate.SharedKeys.v00580, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, maskMove0), (EN.Certificate.SharedKeys.v00120, maskMove7), (EN.Certificate.SharedKeys.v00280, maskMove2), (EN.Certificate.SharedKeys.v00403, maskMove6), (EN.Certificate.SharedKeys.v00580, maskMove4)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-207611) 16777216, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00221, maskMove8), (EN.Certificate.SharedKeys.v01014, maskMove9), (EN.Certificate.SharedKeys.v01961, maskMove10), (EN.Certificate.SharedKeys.v01420, maskMove11), (EN.Certificate.SharedKeys.v02243, maskMove12), (EN.Certificate.SharedKeys.v02523, maskMove13), (EN.Certificate.SharedKeys.v02724, maskMove14), (EN.Certificate.SharedKeys.v02776, maskMove15), (EN.Certificate.SharedKeys.v03059, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3022607) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00223, maskMove8), (EN.Certificate.SharedKeys.v01084, maskMove17), (EN.Certificate.SharedKeys.v01380, maskMove18), (EN.Certificate.SharedKeys.v01905, maskMove19), (EN.Certificate.SharedKeys.v02153, maskMove20), (EN.Certificate.SharedKeys.v02523, maskMove13), (EN.Certificate.SharedKeys.v02724, maskMove14), (EN.Certificate.SharedKeys.v02776, maskMove15), (EN.Certificate.SharedKeys.v03059, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1458871) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00229, maskMove8), (EN.Certificate.SharedKeys.v00865, maskMove21), (EN.Certificate.SharedKeys.v01242, maskMove22), (EN.Certificate.SharedKeys.v01905, maskMove19), (EN.Certificate.SharedKeys.v02153, maskMove20), (EN.Certificate.SharedKeys.v01420, maskMove11), (EN.Certificate.SharedKeys.v02243, maskMove12), (EN.Certificate.SharedKeys.v02776, maskMove15), (EN.Certificate.SharedKeys.v03059, maskMove16)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (4389713) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00239, maskMove8), (EN.Certificate.SharedKeys.v00810, maskMove23), (EN.Certificate.SharedKeys.v01242, maskMove22), (EN.Certificate.SharedKeys.v01380, maskMove18), (EN.Certificate.SharedKeys.v02153, maskMove20), (EN.Certificate.SharedKeys.v01961, maskMove10), (EN.Certificate.SharedKeys.v02243, maskMove12), (EN.Certificate.SharedKeys.v02724, maskMove14), (EN.Certificate.SharedKeys.v03059, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1641083) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01075, maskMove24), (EN.Certificate.SharedKeys.v04942, maskMove25), (EN.Certificate.SharedKeys.v06028, maskMove26), (EN.Certificate.SharedKeys.v05469, maskMove27), (EN.Certificate.SharedKeys.v06364, maskMove28), (EN.Certificate.SharedKeys.v07076, maskMove29), (EN.Certificate.SharedKeys.v08645, maskMove30), (EN.Certificate.SharedKeys.v08334, maskMove31), (EN.Certificate.SharedKeys.v08903, maskMove32), (EN.Certificate.SharedKeys.v09494, maskMove33), (EN.Certificate.SharedKeys.v09575, maskMove34), (EN.Certificate.SharedKeys.v09603, maskMove35), (EN.Certificate.SharedKeys.v09733, maskMove36), (EN.Certificate.SharedKeys.v09793, maskMove37), (EN.Certificate.SharedKeys.v10010, maskMove38), (EN.Certificate.SharedKeys.v10046, maskMove39), (EN.Certificate.SharedKeys.v10205, maskMove40)]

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
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (703675) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01084, maskMove24), (EN.Certificate.SharedKeys.v03963, maskMove41), (EN.Certificate.SharedKeys.v04246, maskMove42), (EN.Certificate.SharedKeys.v05194, maskMove43), (EN.Certificate.SharedKeys.v05865, maskMove44), (EN.Certificate.SharedKeys.v06000, maskMove45), (EN.Certificate.SharedKeys.v06299, maskMove46), (EN.Certificate.SharedKeys.v08571, maskMove47), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v05469, maskMove27), (EN.Certificate.SharedKeys.v06364, maskMove28), (EN.Certificate.SharedKeys.v08334, maskMove31), (EN.Certificate.SharedKeys.v08903, maskMove32), (EN.Certificate.SharedKeys.v09603, maskMove35), (EN.Certificate.SharedKeys.v09733, maskMove36), (EN.Certificate.SharedKeys.v10046, maskMove39), (EN.Certificate.SharedKeys.v10205, maskMove40)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-40871) 4194304, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01080, maskMove24), (EN.Certificate.SharedKeys.v04741, maskMove49), (EN.Certificate.SharedKeys.v05144, maskMove50), (EN.Certificate.SharedKeys.v05194, maskMove43), (EN.Certificate.SharedKeys.v05865, maskMove44), (EN.Certificate.SharedKeys.v07093, maskMove51), (EN.Certificate.SharedKeys.v08275, maskMove52), (EN.Certificate.SharedKeys.v08571, maskMove47), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v07076, maskMove29), (EN.Certificate.SharedKeys.v08645, maskMove30), (EN.Certificate.SharedKeys.v08334, maskMove31), (EN.Certificate.SharedKeys.v08903, maskMove32), (EN.Certificate.SharedKeys.v09793, maskMove37), (EN.Certificate.SharedKeys.v10010, maskMove38), (EN.Certificate.SharedKeys.v10046, maskMove39), (EN.Certificate.SharedKeys.v10205, maskMove40)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2517397) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01089, maskMove24), (EN.Certificate.SharedKeys.v03924, maskMove53), (EN.Certificate.SharedKeys.v04246, maskMove42), (EN.Certificate.SharedKeys.v05144, maskMove50), (EN.Certificate.SharedKeys.v05865, maskMove44), (EN.Certificate.SharedKeys.v05450, maskMove54), (EN.Certificate.SharedKeys.v06299, maskMove46), (EN.Certificate.SharedKeys.v08275, maskMove52), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v06028, maskMove26), (EN.Certificate.SharedKeys.v06364, maskMove28), (EN.Certificate.SharedKeys.v08645, maskMove30), (EN.Certificate.SharedKeys.v08903, maskMove32), (EN.Certificate.SharedKeys.v09575, maskMove34), (EN.Certificate.SharedKeys.v09733, maskMove36), (EN.Certificate.SharedKeys.v10010, maskMove38), (EN.Certificate.SharedKeys.v10205, maskMove40)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-910531) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01077, maskMove24), (EN.Certificate.SharedKeys.v04969, maskMove55), (EN.Certificate.SharedKeys.v05450, maskMove54), (EN.Certificate.SharedKeys.v06000, maskMove45), (EN.Certificate.SharedKeys.v06299, maskMove46), (EN.Certificate.SharedKeys.v07093, maskMove51), (EN.Certificate.SharedKeys.v08275, maskMove52), (EN.Certificate.SharedKeys.v08571, maskMove47), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v09494, maskMove33), (EN.Certificate.SharedKeys.v09575, maskMove34), (EN.Certificate.SharedKeys.v09603, maskMove35), (EN.Certificate.SharedKeys.v09733, maskMove36), (EN.Certificate.SharedKeys.v09793, maskMove37), (EN.Certificate.SharedKeys.v10010, maskMove38), (EN.Certificate.SharedKeys.v10046, maskMove39), (EN.Certificate.SharedKeys.v10205, maskMove40)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, maskMove0), (EN.Certificate.SharedKeys.v00119, maskMove56), (EN.Certificate.SharedKeys.v00279, maskMove2), (EN.Certificate.SharedKeys.v00399, maskMove57), (EN.Certificate.SharedKeys.v00579, maskMove4)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00021, maskMove0), (EN.Certificate.SharedKeys.v00167, maskMove1), (EN.Certificate.SharedKeys.v00279, maskMove2), (EN.Certificate.SharedKeys.v00474, maskMove3), (EN.Certificate.SharedKeys.v00579, maskMove4)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, maskMove0), (EN.Certificate.SharedKeys.v00216, maskMove5), (EN.Certificate.SharedKeys.v00399, maskMove57), (EN.Certificate.SharedKeys.v00474, maskMove3), (EN.Certificate.SharedKeys.v00579, maskMove4)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-64847) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00168, maskMove8), (EN.Certificate.SharedKeys.v00753, maskMove58), (EN.Certificate.SharedKeys.v01108, maskMove22), (EN.Certificate.SharedKeys.v01833, maskMove59), (EN.Certificate.SharedKeys.v02029, maskMove20), (EN.Certificate.SharedKeys.v01282, maskMove11), (EN.Certificate.SharedKeys.v02031, maskMove12), (EN.Certificate.SharedKeys.v02626, maskMove60), (EN.Certificate.SharedKeys.v03022, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows04512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04528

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
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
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
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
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
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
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
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4350741) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00163, maskMove0), (EN.Certificate.SharedKeys.v01007, maskMove1), (EN.Certificate.SharedKeys.v01835, maskMove2), (EN.Certificate.SharedKeys.v01282, maskMove3), (EN.Certificate.SharedKeys.v02031, maskMove4), (EN.Certificate.SharedKeys.v02514, maskMove5), (EN.Certificate.SharedKeys.v02621, maskMove6), (EN.Certificate.SharedKeys.v02626, maskMove7), (EN.Certificate.SharedKeys.v03022, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (157275) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00170, maskMove9), (EN.Certificate.SharedKeys.v00750, maskMove10), (EN.Certificate.SharedKeys.v01108, maskMove11), (EN.Certificate.SharedKeys.v01273, maskMove12), (EN.Certificate.SharedKeys.v02029, maskMove13), (EN.Certificate.SharedKeys.v01835, maskMove2), (EN.Certificate.SharedKeys.v02031, maskMove4), (EN.Certificate.SharedKeys.v02621, maskMove6), (EN.Certificate.SharedKeys.v03022, maskMove8)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6311) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00165, maskMove9), (EN.Certificate.SharedKeys.v00998, maskMove14), (EN.Certificate.SharedKeys.v01273, maskMove12), (EN.Certificate.SharedKeys.v01833, maskMove15), (EN.Certificate.SharedKeys.v02029, maskMove13), (EN.Certificate.SharedKeys.v02514, maskMove5), (EN.Certificate.SharedKeys.v02621, maskMove6), (EN.Certificate.SharedKeys.v02626, maskMove7), (EN.Certificate.SharedKeys.v03022, maskMove8)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1269025) 16777216, #[(⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01014, maskMove16), (EN.Certificate.SharedKeys.v03899, maskMove17), (EN.Certificate.SharedKeys.v04211, maskMove18), (EN.Certificate.SharedKeys.v05068, maskMove19), (EN.Certificate.SharedKeys.v05823, maskMove20), (EN.Certificate.SharedKeys.v05414, maskMove21), (EN.Certificate.SharedKeys.v06259, maskMove22), (EN.Certificate.SharedKeys.v08231, maskMove23), (EN.Certificate.SharedKeys.v08714, maskMove24), (EN.Certificate.SharedKeys.v06052, maskMove25), (EN.Certificate.SharedKeys.v06383, maskMove26), (EN.Certificate.SharedKeys.v08617, maskMove27), (EN.Certificate.SharedKeys.v08888, maskMove28), (EN.Certificate.SharedKeys.v09537, maskMove29), (EN.Certificate.SharedKeys.v09708, maskMove30), (EN.Certificate.SharedKeys.v09983, maskMove31), (EN.Certificate.SharedKeys.v10180, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2954093) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 692, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01002, maskMove16), (EN.Certificate.SharedKeys.v04941, maskMove33), (EN.Certificate.SharedKeys.v05414, maskMove21), (EN.Certificate.SharedKeys.v05971, maskMove34), (EN.Certificate.SharedKeys.v06259, maskMove22), (EN.Certificate.SharedKeys.v07015, maskMove35), (EN.Certificate.SharedKeys.v08231, maskMove23), (EN.Certificate.SharedKeys.v08540, maskMove36), (EN.Certificate.SharedKeys.v08714, maskMove24), (EN.Certificate.SharedKeys.v09495, maskMove37), (EN.Certificate.SharedKeys.v09537, maskMove29), (EN.Certificate.SharedKeys.v09601, maskMove38), (EN.Certificate.SharedKeys.v09708, maskMove30), (EN.Certificate.SharedKeys.v09763, maskMove39), (EN.Certificate.SharedKeys.v09983, maskMove31), (EN.Certificate.SharedKeys.v10031, maskMove40), (EN.Certificate.SharedKeys.v10180, maskMove32)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2192265) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01009, maskMove16), (EN.Certificate.SharedKeys.v03950, maskMove41), (EN.Certificate.SharedKeys.v04211, maskMove18), (EN.Certificate.SharedKeys.v05172, maskMove42), (EN.Certificate.SharedKeys.v05823, maskMove20), (EN.Certificate.SharedKeys.v05971, maskMove34), (EN.Certificate.SharedKeys.v06259, maskMove22), (EN.Certificate.SharedKeys.v08540, maskMove36), (EN.Certificate.SharedKeys.v08714, maskMove24), (EN.Certificate.SharedKeys.v05479, maskMove43), (EN.Certificate.SharedKeys.v06383, maskMove26), (EN.Certificate.SharedKeys.v08314, maskMove44), (EN.Certificate.SharedKeys.v08888, maskMove28), (EN.Certificate.SharedKeys.v09601, maskMove38), (EN.Certificate.SharedKeys.v09708, maskMove30), (EN.Certificate.SharedKeys.v10031, maskMove40), (EN.Certificate.SharedKeys.v10180, maskMove32)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2758771) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01005, maskMove16), (EN.Certificate.SharedKeys.v04697, maskMove45), (EN.Certificate.SharedKeys.v05068, maskMove19), (EN.Certificate.SharedKeys.v05172, maskMove42), (EN.Certificate.SharedKeys.v05823, maskMove20), (EN.Certificate.SharedKeys.v07015, maskMove35), (EN.Certificate.SharedKeys.v08231, maskMove23), (EN.Certificate.SharedKeys.v08540, maskMove36), (EN.Certificate.SharedKeys.v08714, maskMove24), (EN.Certificate.SharedKeys.v07040, maskMove46), (EN.Certificate.SharedKeys.v08617, maskMove27), (EN.Certificate.SharedKeys.v08314, maskMove44), (EN.Certificate.SharedKeys.v08888, maskMove28), (EN.Certificate.SharedKeys.v09763, maskMove39), (EN.Certificate.SharedKeys.v09983, maskMove31), (EN.Certificate.SharedKeys.v10031, maskMove40), (EN.Certificate.SharedKeys.v10180, maskMove32)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (11037) 8388608, #[(⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01001, maskMove16), (EN.Certificate.SharedKeys.v04987, maskMove47), (EN.Certificate.SharedKeys.v06052, maskMove25), (EN.Certificate.SharedKeys.v05479, maskMove43), (EN.Certificate.SharedKeys.v06383, maskMove26), (EN.Certificate.SharedKeys.v07040, maskMove46), (EN.Certificate.SharedKeys.v08617, maskMove27), (EN.Certificate.SharedKeys.v08314, maskMove44), (EN.Certificate.SharedKeys.v08888, maskMove28), (EN.Certificate.SharedKeys.v09495, maskMove37), (EN.Certificate.SharedKeys.v09537, maskMove29), (EN.Certificate.SharedKeys.v09601, maskMove38), (EN.Certificate.SharedKeys.v09708, maskMove30), (EN.Certificate.SharedKeys.v09763, maskMove39), (EN.Certificate.SharedKeys.v09983, maskMove31), (EN.Certificate.SharedKeys.v10031, maskMove40), (EN.Certificate.SharedKeys.v10180, maskMove32)]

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
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1326945) 67108864, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04942, maskMove48), (EN.Certificate.SharedKeys.v16244, maskMove49), (EN.Certificate.SharedKeys.v16896, maskMove50), (EN.Certificate.SharedKeys.v17014, maskMove51), (EN.Certificate.SharedKeys.v18439, maskMove52), (EN.Certificate.SharedKeys.v17991, maskMove53), (EN.Certificate.SharedKeys.v18452, maskMove54), (EN.Certificate.SharedKeys.v21903, maskMove55), (EN.Certificate.SharedKeys.v22531, maskMove56), (EN.Certificate.SharedKeys.v18200, maskMove57), (EN.Certificate.SharedKeys.v22153, maskMove58), (EN.Certificate.SharedKeys.v19025, maskMove59), (EN.Certificate.SharedKeys.v22718, maskMove60), (EN.Certificate.SharedKeys.v25620, maskMove61), (EN.Certificate.SharedKeys.v25747, maskMove62), (EN.Certificate.SharedKeys.v25991, maskMove63), (EN.Certificate.SharedKeys.v26552, maskMove64), (EN.Certificate.SharedKeys.v22039, maskMove65), (EN.Certificate.SharedKeys.v22166, maskMove66), (EN.Certificate.SharedKeys.v24690, maskMove67), (EN.Certificate.SharedKeys.v25768, maskMove68), (EN.Certificate.SharedKeys.v22665, maskMove69), (EN.Certificate.SharedKeys.v22739, maskMove70), (EN.Certificate.SharedKeys.v26536, maskMove71), (EN.Certificate.SharedKeys.v26591, maskMove72), (EN.Certificate.SharedKeys.v27403, maskMove73), (EN.Certificate.SharedKeys.v27435, maskMove74), (EN.Certificate.SharedKeys.v27495, maskMove75), (EN.Certificate.SharedKeys.v27595, maskMove76), (EN.Certificate.SharedKeys.v27549, maskMove77), (EN.Certificate.SharedKeys.v27604, maskMove78), (EN.Certificate.SharedKeys.v27675, maskMove79), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-650737) 67108864, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04941, maskMove48), (EN.Certificate.SharedKeys.v16254, maskMove81), (EN.Certificate.SharedKeys.v16896, maskMove50), (EN.Certificate.SharedKeys.v18009, maskMove82), (EN.Certificate.SharedKeys.v18439, maskMove52), (EN.Certificate.SharedKeys.v17025, maskMove83), (EN.Certificate.SharedKeys.v18452, maskMove54), (EN.Certificate.SharedKeys.v21916, maskMove84), (EN.Certificate.SharedKeys.v22531, maskMove56), (EN.Certificate.SharedKeys.v22028, maskMove85), (EN.Certificate.SharedKeys.v22153, maskMove58), (EN.Certificate.SharedKeys.v22654, maskMove86), (EN.Certificate.SharedKeys.v22718, maskMove60), (EN.Certificate.SharedKeys.v24696, maskMove87), (EN.Certificate.SharedKeys.v25747, maskMove62), (EN.Certificate.SharedKeys.v26497, maskMove88), (EN.Certificate.SharedKeys.v26552, maskMove64), (EN.Certificate.SharedKeys.v18210, maskMove89), (EN.Certificate.SharedKeys.v22166, maskMove66), (EN.Certificate.SharedKeys.v25632, maskMove90), (EN.Certificate.SharedKeys.v25768, maskMove68), (EN.Certificate.SharedKeys.v19043, maskMove91), (EN.Certificate.SharedKeys.v22739, maskMove70), (EN.Certificate.SharedKeys.v26021, maskMove92), (EN.Certificate.SharedKeys.v26591, maskMove72), (EN.Certificate.SharedKeys.v27415, maskMove93), (EN.Certificate.SharedKeys.v27435, maskMove74), (EN.Certificate.SharedKeys.v27540, maskMove94), (EN.Certificate.SharedKeys.v27595, maskMove76), (EN.Certificate.SharedKeys.v27504, maskMove95), (EN.Certificate.SharedKeys.v27604, maskMove78), (EN.Certificate.SharedKeys.v27684, maskMove96), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-6007465) 67108864, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04940, maskMove48), (EN.Certificate.SharedKeys.v16688, maskMove97), (EN.Certificate.SharedKeys.v17014, maskMove51), (EN.Certificate.SharedKeys.v18009, maskMove82), (EN.Certificate.SharedKeys.v18439, maskMove52), (EN.Certificate.SharedKeys.v21785, maskMove98), (EN.Certificate.SharedKeys.v21903, maskMove55), (EN.Certificate.SharedKeys.v21916, maskMove84), (EN.Certificate.SharedKeys.v22531, maskMove56), (EN.Certificate.SharedKeys.v18920, maskMove99), (EN.Certificate.SharedKeys.v19025, maskMove59), (EN.Certificate.SharedKeys.v22654, maskMove86), (EN.Certificate.SharedKeys.v22718, maskMove60), (EN.Certificate.SharedKeys.v25958, maskMove100), (EN.Certificate.SharedKeys.v25991, maskMove63), (EN.Certificate.SharedKeys.v26497, maskMove88), (EN.Certificate.SharedKeys.v26552, maskMove64), (EN.Certificate.SharedKeys.v24476, maskMove101), (EN.Certificate.SharedKeys.v24690, maskMove67), (EN.Certificate.SharedKeys.v25632, maskMove90), (EN.Certificate.SharedKeys.v25768, maskMove68), (EN.Certificate.SharedKeys.v25973, maskMove102), (EN.Certificate.SharedKeys.v26536, maskMove71), (EN.Certificate.SharedKeys.v26021, maskMove92), (EN.Certificate.SharedKeys.v26591, maskMove72), (EN.Certificate.SharedKeys.v27461, maskMove103), (EN.Certificate.SharedKeys.v27495, maskMove75), (EN.Certificate.SharedKeys.v27540, maskMove94), (EN.Certificate.SharedKeys.v27595, maskMove76), (EN.Certificate.SharedKeys.v27626, maskMove104), (EN.Certificate.SharedKeys.v27675, maskMove79), (EN.Certificate.SharedKeys.v27684, maskMove96), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (3727593) 67108864, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04939, maskMove48), (EN.Certificate.SharedKeys.v16673, maskMove105), (EN.Certificate.SharedKeys.v17991, maskMove53), (EN.Certificate.SharedKeys.v17025, maskMove83), (EN.Certificate.SharedKeys.v18452, maskMove54), (EN.Certificate.SharedKeys.v21785, maskMove98), (EN.Certificate.SharedKeys.v21903, maskMove55), (EN.Certificate.SharedKeys.v21916, maskMove84), (EN.Certificate.SharedKeys.v22531, maskMove56), (EN.Certificate.SharedKeys.v24462, maskMove106), (EN.Certificate.SharedKeys.v25620, maskMove61), (EN.Certificate.SharedKeys.v24696, maskMove87), (EN.Certificate.SharedKeys.v25747, maskMove62), (EN.Certificate.SharedKeys.v25958, maskMove100), (EN.Certificate.SharedKeys.v25991, maskMove63), (EN.Certificate.SharedKeys.v26497, maskMove88), (EN.Certificate.SharedKeys.v26552, maskMove64), (EN.Certificate.SharedKeys.v18929, maskMove107), (EN.Certificate.SharedKeys.v22665, maskMove69), (EN.Certificate.SharedKeys.v19043, maskMove91), (EN.Certificate.SharedKeys.v22739, maskMove70), (EN.Certificate.SharedKeys.v25973, maskMove102), (EN.Certificate.SharedKeys.v26536, maskMove71), (EN.Certificate.SharedKeys.v26021, maskMove92), (EN.Certificate.SharedKeys.v26591, maskMove72), (EN.Certificate.SharedKeys.v27449, maskMove108), (EN.Certificate.SharedKeys.v27549, maskMove77), (EN.Certificate.SharedKeys.v27504, maskMove95), (EN.Certificate.SharedKeys.v27604, maskMove78), (EN.Certificate.SharedKeys.v27626, maskMove104), (EN.Certificate.SharedKeys.v27675, maskMove79), (EN.Certificate.SharedKeys.v27684, maskMove96), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-429503) 67108864, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04938, maskMove48), (EN.Certificate.SharedKeys.v17963, maskMove109), (EN.Certificate.SharedKeys.v18200, maskMove57), (EN.Certificate.SharedKeys.v22028, maskMove85), (EN.Certificate.SharedKeys.v22153, maskMove58), (EN.Certificate.SharedKeys.v18920, maskMove99), (EN.Certificate.SharedKeys.v19025, maskMove59), (EN.Certificate.SharedKeys.v22654, maskMove86), (EN.Certificate.SharedKeys.v22718, maskMove60), (EN.Certificate.SharedKeys.v24462, maskMove106), (EN.Certificate.SharedKeys.v25620, maskMove61), (EN.Certificate.SharedKeys.v24696, maskMove87), (EN.Certificate.SharedKeys.v25747, maskMove62), (EN.Certificate.SharedKeys.v25958, maskMove100), (EN.Certificate.SharedKeys.v25991, maskMove63), (EN.Certificate.SharedKeys.v26497, maskMove88), (EN.Certificate.SharedKeys.v26552, maskMove64), (EN.Certificate.SharedKeys.v27394, maskMove110), (EN.Certificate.SharedKeys.v27403, maskMove73), (EN.Certificate.SharedKeys.v27415, maskMove93), (EN.Certificate.SharedKeys.v27435, maskMove74), (EN.Certificate.SharedKeys.v27461, maskMove103), (EN.Certificate.SharedKeys.v27495, maskMove75), (EN.Certificate.SharedKeys.v27540, maskMove94), (EN.Certificate.SharedKeys.v27595, maskMove76), (EN.Certificate.SharedKeys.v27449, maskMove108), (EN.Certificate.SharedKeys.v27549, maskMove77), (EN.Certificate.SharedKeys.v27504, maskMove95), (EN.Certificate.SharedKeys.v27604, maskMove78), (EN.Certificate.SharedKeys.v27626, maskMove104), (EN.Certificate.SharedKeys.v27675, maskMove79), (EN.Certificate.SharedKeys.v27684, maskMove96), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-750417) 33554432, #[(⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04937, maskMove48), (EN.Certificate.SharedKeys.v17973, maskMove111), (EN.Certificate.SharedKeys.v22039, maskMove65), (EN.Certificate.SharedKeys.v18210, maskMove89), (EN.Certificate.SharedKeys.v22166, maskMove66), (EN.Certificate.SharedKeys.v24476, maskMove101), (EN.Certificate.SharedKeys.v24690, maskMove67), (EN.Certificate.SharedKeys.v25632, maskMove90), (EN.Certificate.SharedKeys.v25768, maskMove68), (EN.Certificate.SharedKeys.v18929, maskMove107), (EN.Certificate.SharedKeys.v22665, maskMove69), (EN.Certificate.SharedKeys.v19043, maskMove91), (EN.Certificate.SharedKeys.v22739, maskMove70), (EN.Certificate.SharedKeys.v25973, maskMove102), (EN.Certificate.SharedKeys.v26536, maskMove71), (EN.Certificate.SharedKeys.v26021, maskMove92), (EN.Certificate.SharedKeys.v26591, maskMove72), (EN.Certificate.SharedKeys.v27394, maskMove110), (EN.Certificate.SharedKeys.v27403, maskMove73), (EN.Certificate.SharedKeys.v27415, maskMove93), (EN.Certificate.SharedKeys.v27435, maskMove74), (EN.Certificate.SharedKeys.v27461, maskMove103), (EN.Certificate.SharedKeys.v27495, maskMove75), (EN.Certificate.SharedKeys.v27540, maskMove94), (EN.Certificate.SharedKeys.v27595, maskMove76), (EN.Certificate.SharedKeys.v27449, maskMove108), (EN.Certificate.SharedKeys.v27549, maskMove77), (EN.Certificate.SharedKeys.v27504, maskMove95), (EN.Certificate.SharedKeys.v27604, maskMove78), (EN.Certificate.SharedKeys.v27626, maskMove104), (EN.Certificate.SharedKeys.v27675, maskMove79), (EN.Certificate.SharedKeys.v27684, maskMove96), (EN.Certificate.SharedKeys.v27717, maskMove80)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-13642501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, maskMove112), (EN.Certificate.SharedKeys.v00141, maskMove113), (EN.Certificate.SharedKeys.v00329, maskMove114), (EN.Certificate.SharedKeys.v00338, maskMove115), (EN.Certificate.SharedKeys.v00611, maskMove116)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7297) 262144, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00049, maskMove112), (EN.Certificate.SharedKeys.v00190, maskMove117), (EN.Certificate.SharedKeys.v00338, maskMove115), (EN.Certificate.SharedKeys.v00490, maskMove118), (EN.Certificate.SharedKeys.v00611, maskMove116)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04528
end
