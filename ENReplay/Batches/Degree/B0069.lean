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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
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
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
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
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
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
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591667
  destination := 43879
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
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
  source := 1706355
  destination := 44281
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707379
  destination := 44283
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722739
  destination := 44283
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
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
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18771
  destination := 2419
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19795
  destination := 2923
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149843
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150867
  destination := 39527
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543059
  destination := 6829
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544083
  destination := 39527
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674131
  destination := 43878
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675155
  destination := 44006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067347
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1068371
  destination := 7085
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1199443
  destination := 43879
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591635
  destination := 43815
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
  source := 1722707
  destination := 44281
  witness := ⟨#[2, 3, 1, 6, 4, 5, 0], #[6, 2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723731
  destination := 44283
  witness := ⟨#[3, 1, 2, 5, 6, 4, 0], #[6, 1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133459
  destination := 6821
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 134483
  destination := 6829
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657747
  destination := 43814
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 658771
  destination := 43878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706323
  destination := 44280
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1707347
  destination := 44281
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526675
  destination := 6821
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 527699
  destination := 39523
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575251
  destination := 43814
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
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
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-89367) 33554432, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04908, maskMove0), (EN.Certificate.SharedKeys.v16230, maskMove1), (EN.Certificate.SharedKeys.v16875, maskMove2), (EN.Certificate.SharedKeys.v16880, maskMove3), (EN.Certificate.SharedKeys.v18374, maskMove4), (EN.Certificate.SharedKeys.v18083, maskMove5), (EN.Certificate.SharedKeys.v18842, maskMove6), (EN.Certificate.SharedKeys.v21858, maskMove7), (EN.Certificate.SharedKeys.v22500, maskMove8), (EN.Certificate.SharedKeys.v18091, maskMove9), (EN.Certificate.SharedKeys.v21867, maskMove10), (EN.Certificate.SharedKeys.v18846, maskMove11), (EN.Certificate.SharedKeys.v22505, maskMove12), (EN.Certificate.SharedKeys.v25647, maskMove13), (EN.Certificate.SharedKeys.v25793, maskMove14), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v21771, maskMove17), (EN.Certificate.SharedKeys.v21867, maskMove18), (EN.Certificate.SharedKeys.v21888, maskMove19), (EN.Certificate.SharedKeys.v22505, maskMove20), (EN.Certificate.SharedKeys.v25738, maskMove21), (EN.Certificate.SharedKeys.v25793, maskMove22), (EN.Certificate.SharedKeys.v26428, maskMove23), (EN.Certificate.SharedKeys.v26466, maskMove24), (EN.Certificate.SharedKeys.v25777, maskMove25), (EN.Certificate.SharedKeys.v26455, maskMove26), (EN.Certificate.SharedKeys.v25832, maskMove27), (EN.Certificate.SharedKeys.v26493, maskMove28), (EN.Certificate.SharedKeys.v27323, maskMove29), (EN.Certificate.SharedKeys.v27361, maskMove30), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-89367) 33554432, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04908, maskMove0), (EN.Certificate.SharedKeys.v16230, maskMove1), (EN.Certificate.SharedKeys.v16875, maskMove2), (EN.Certificate.SharedKeys.v16880, maskMove3), (EN.Certificate.SharedKeys.v18374, maskMove4), (EN.Certificate.SharedKeys.v18083, maskMove5), (EN.Certificate.SharedKeys.v18842, maskMove6), (EN.Certificate.SharedKeys.v21858, maskMove7), (EN.Certificate.SharedKeys.v22500, maskMove8), (EN.Certificate.SharedKeys.v18091, maskMove9), (EN.Certificate.SharedKeys.v21867, maskMove10), (EN.Certificate.SharedKeys.v18846, maskMove11), (EN.Certificate.SharedKeys.v22505, maskMove12), (EN.Certificate.SharedKeys.v25647, maskMove13), (EN.Certificate.SharedKeys.v25793, maskMove14), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v21771, maskMove17), (EN.Certificate.SharedKeys.v21867, maskMove18), (EN.Certificate.SharedKeys.v21888, maskMove19), (EN.Certificate.SharedKeys.v22505, maskMove20), (EN.Certificate.SharedKeys.v25738, maskMove21), (EN.Certificate.SharedKeys.v25793, maskMove22), (EN.Certificate.SharedKeys.v26428, maskMove23), (EN.Certificate.SharedKeys.v26466, maskMove24), (EN.Certificate.SharedKeys.v25777, maskMove25), (EN.Certificate.SharedKeys.v26455, maskMove26), (EN.Certificate.SharedKeys.v25832, maskMove27), (EN.Certificate.SharedKeys.v26493, maskMove28), (EN.Certificate.SharedKeys.v27323, maskMove29), (EN.Certificate.SharedKeys.v27361, maskMove30), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-45685) 33554432, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04907, maskMove33), (EN.Certificate.SharedKeys.v16240, maskMove34), (EN.Certificate.SharedKeys.v16880, maskMove3), (EN.Certificate.SharedKeys.v16880, maskMove35), (EN.Certificate.SharedKeys.v18374, maskMove4), (EN.Certificate.SharedKeys.v21766, maskMove36), (EN.Certificate.SharedKeys.v21858, maskMove7), (EN.Certificate.SharedKeys.v21858, maskMove37), (EN.Certificate.SharedKeys.v22500, maskMove8), (EN.Certificate.SharedKeys.v18109, maskMove38), (EN.Certificate.SharedKeys.v18846, maskMove11), (EN.Certificate.SharedKeys.v21888, maskMove39), (EN.Certificate.SharedKeys.v22505, maskMove12), (EN.Certificate.SharedKeys.v25747, maskMove40), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26428, maskMove41), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v18109, maskMove42), (EN.Certificate.SharedKeys.v21888, maskMove19), (EN.Certificate.SharedKeys.v18846, maskMove43), (EN.Certificate.SharedKeys.v22505, maskMove20), (EN.Certificate.SharedKeys.v25747, maskMove44), (EN.Certificate.SharedKeys.v26428, maskMove23), (EN.Certificate.SharedKeys.v25802, maskMove45), (EN.Certificate.SharedKeys.v26466, maskMove24), (EN.Certificate.SharedKeys.v25664, maskMove46), (EN.Certificate.SharedKeys.v25832, maskMove27), (EN.Certificate.SharedKeys.v25832, maskMove47), (EN.Certificate.SharedKeys.v26493, maskMove28), (EN.Certificate.SharedKeys.v27332, maskMove48), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27365, maskMove49), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (229503) 16777216, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04906, maskMove33), (EN.Certificate.SharedKeys.v17924, maskMove50), (EN.Certificate.SharedKeys.v18083, maskMove5), (EN.Certificate.SharedKeys.v18083, maskMove51), (EN.Certificate.SharedKeys.v18842, maskMove6), (EN.Certificate.SharedKeys.v21766, maskMove36), (EN.Certificate.SharedKeys.v21858, maskMove7), (EN.Certificate.SharedKeys.v21858, maskMove37), (EN.Certificate.SharedKeys.v22500, maskMove8), (EN.Certificate.SharedKeys.v25620, maskMove52), (EN.Certificate.SharedKeys.v25647, maskMove13), (EN.Certificate.SharedKeys.v25738, maskMove53), (EN.Certificate.SharedKeys.v25793, maskMove14), (EN.Certificate.SharedKeys.v25747, maskMove40), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26428, maskMove41), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v25620, maskMove54), (EN.Certificate.SharedKeys.v25738, maskMove21), (EN.Certificate.SharedKeys.v25647, maskMove55), (EN.Certificate.SharedKeys.v25793, maskMove22), (EN.Certificate.SharedKeys.v25747, maskMove44), (EN.Certificate.SharedKeys.v26428, maskMove23), (EN.Certificate.SharedKeys.v25802, maskMove45), (EN.Certificate.SharedKeys.v26466, maskMove24), (EN.Certificate.SharedKeys.v27296, maskMove56), (EN.Certificate.SharedKeys.v27323, maskMove29), (EN.Certificate.SharedKeys.v27323, maskMove57), (EN.Certificate.SharedKeys.v27361, maskMove30), (EN.Certificate.SharedKeys.v27332, maskMove48), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27365, maskMove49), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (246153) 33554432, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04905, maskMove0), (EN.Certificate.SharedKeys.v17929, maskMove58), (EN.Certificate.SharedKeys.v18091, maskMove9), (EN.Certificate.SharedKeys.v21771, maskMove59), (EN.Certificate.SharedKeys.v21867, maskMove10), (EN.Certificate.SharedKeys.v18109, maskMove38), (EN.Certificate.SharedKeys.v18846, maskMove11), (EN.Certificate.SharedKeys.v21888, maskMove39), (EN.Certificate.SharedKeys.v22505, maskMove12), (EN.Certificate.SharedKeys.v25620, maskMove52), (EN.Certificate.SharedKeys.v25647, maskMove13), (EN.Certificate.SharedKeys.v25738, maskMove53), (EN.Certificate.SharedKeys.v25793, maskMove14), (EN.Certificate.SharedKeys.v25747, maskMove40), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26428, maskMove41), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v25637, maskMove60), (EN.Certificate.SharedKeys.v25777, maskMove25), (EN.Certificate.SharedKeys.v25777, maskMove61), (EN.Certificate.SharedKeys.v26455, maskMove26), (EN.Certificate.SharedKeys.v25664, maskMove46), (EN.Certificate.SharedKeys.v25832, maskMove27), (EN.Certificate.SharedKeys.v25832, maskMove47), (EN.Certificate.SharedKeys.v26493, maskMove28), (EN.Certificate.SharedKeys.v27296, maskMove56), (EN.Certificate.SharedKeys.v27323, maskMove29), (EN.Certificate.SharedKeys.v27323, maskMove57), (EN.Certificate.SharedKeys.v27361, maskMove30), (EN.Certificate.SharedKeys.v27332, maskMove48), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27365, maskMove49), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (246153) 33554432, #[(⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04905, maskMove0), (EN.Certificate.SharedKeys.v17929, maskMove58), (EN.Certificate.SharedKeys.v18091, maskMove9), (EN.Certificate.SharedKeys.v21771, maskMove59), (EN.Certificate.SharedKeys.v21867, maskMove10), (EN.Certificate.SharedKeys.v18109, maskMove38), (EN.Certificate.SharedKeys.v18846, maskMove11), (EN.Certificate.SharedKeys.v21888, maskMove39), (EN.Certificate.SharedKeys.v22505, maskMove12), (EN.Certificate.SharedKeys.v25620, maskMove52), (EN.Certificate.SharedKeys.v25647, maskMove13), (EN.Certificate.SharedKeys.v25738, maskMove53), (EN.Certificate.SharedKeys.v25793, maskMove14), (EN.Certificate.SharedKeys.v25747, maskMove40), (EN.Certificate.SharedKeys.v25802, maskMove15), (EN.Certificate.SharedKeys.v26428, maskMove41), (EN.Certificate.SharedKeys.v26466, maskMove16), (EN.Certificate.SharedKeys.v25637, maskMove60), (EN.Certificate.SharedKeys.v25777, maskMove25), (EN.Certificate.SharedKeys.v25777, maskMove61), (EN.Certificate.SharedKeys.v26455, maskMove26), (EN.Certificate.SharedKeys.v25664, maskMove46), (EN.Certificate.SharedKeys.v25832, maskMove27), (EN.Certificate.SharedKeys.v25832, maskMove47), (EN.Certificate.SharedKeys.v26493, maskMove28), (EN.Certificate.SharedKeys.v27296, maskMove56), (EN.Certificate.SharedKeys.v27323, maskMove29), (EN.Certificate.SharedKeys.v27323, maskMove57), (EN.Certificate.SharedKeys.v27361, maskMove30), (EN.Certificate.SharedKeys.v27332, maskMove48), (EN.Certificate.SharedKeys.v27365, maskMove31), (EN.Certificate.SharedKeys.v27365, maskMove49), (EN.Certificate.SharedKeys.v27388, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3913337) 67108864, #[(⟨3, 7, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -2), (⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00109, maskMove62), (EN.Certificate.SharedKeys.v00323, maskMove63), (EN.Certificate.SharedKeys.v00568, maskMove64), (EN.Certificate.SharedKeys.v00568, maskMove65), (EN.Certificate.SharedKeys.v00712, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (331385) 33554432, #[(⟨3, 7, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00105, maskMove67), (EN.Certificate.SharedKeys.v00391, maskMove68), (EN.Certificate.SharedKeys.v00568, maskMove64), (EN.Certificate.SharedKeys.v00656, maskMove69), (EN.Certificate.SharedKeys.v00712, maskMove66)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (331385) 33554432, #[(⟨3, 7, 0, 1, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1463797) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00381, maskMove63), (EN.Certificate.SharedKeys.v01138, maskMove70), (EN.Certificate.SharedKeys.v01512, maskMove71), (EN.Certificate.SharedKeys.v02099, maskMove72), (EN.Certificate.SharedKeys.v02337, maskMove73), (EN.Certificate.SharedKeys.v02602, maskMove74), (EN.Certificate.SharedKeys.v02893, maskMove75), (EN.Certificate.SharedKeys.v03205, maskMove76), (EN.Certificate.SharedKeys.v03451, maskMove77)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1578877) 33554432, #[(⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00378, maskMove63), (EN.Certificate.SharedKeys.v01214, maskMove78), (EN.Certificate.SharedKeys.v01591, maskMove79), (EN.Certificate.SharedKeys.v02099, maskMove72), (EN.Certificate.SharedKeys.v02337, maskMove73), (EN.Certificate.SharedKeys.v02746, maskMove80), (EN.Certificate.SharedKeys.v03008, maskMove81), (EN.Certificate.SharedKeys.v03205, maskMove76), (EN.Certificate.SharedKeys.v03451, maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1147429) 33554432, #[(⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00391, maskMove63), (EN.Certificate.SharedKeys.v00934, maskMove82), (EN.Certificate.SharedKeys.v01512, maskMove71), (EN.Certificate.SharedKeys.v01591, maskMove79), (EN.Certificate.SharedKeys.v02337, maskMove73), (EN.Certificate.SharedKeys.v02469, maskMove83), (EN.Certificate.SharedKeys.v02893, maskMove75), (EN.Certificate.SharedKeys.v03008, maskMove81), (EN.Certificate.SharedKeys.v03451, maskMove77)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2408851) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00377, maskMove63), (EN.Certificate.SharedKeys.v01999, maskMove84), (EN.Certificate.SharedKeys.v02469, maskMove83), (EN.Certificate.SharedKeys.v02602, maskMove74), (EN.Certificate.SharedKeys.v02893, maskMove75), (EN.Certificate.SharedKeys.v02746, maskMove80), (EN.Certificate.SharedKeys.v03008, maskMove81), (EN.Certificate.SharedKeys.v03205, maskMove76), (EN.Certificate.SharedKeys.v03451, maskMove77)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2796823) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01210, maskMove85), (EN.Certificate.SharedKeys.v04913, maskMove86), (EN.Certificate.SharedKeys.v05287, maskMove87), (EN.Certificate.SharedKeys.v05287, maskMove88), (EN.Certificate.SharedKeys.v05928, maskMove89), (EN.Certificate.SharedKeys.v08251, maskMove90), (EN.Certificate.SharedKeys.v08407, maskMove91), (EN.Certificate.SharedKeys.v08736, maskMove92), (EN.Certificate.SharedKeys.v08991, maskMove93), (EN.Certificate.SharedKeys.v08251, maskMove94), (EN.Certificate.SharedKeys.v08736, maskMove95), (EN.Certificate.SharedKeys.v08407, maskMove96), (EN.Certificate.SharedKeys.v08991, maskMove97), (EN.Certificate.SharedKeys.v10389, maskMove98), (EN.Certificate.SharedKeys.v10673, maskMove99), (EN.Certificate.SharedKeys.v10673, maskMove100), (EN.Certificate.SharedKeys.v10907, maskMove101)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (997501) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01214, maskMove85), (EN.Certificate.SharedKeys.v04014, maskMove102), (EN.Certificate.SharedKeys.v04295, maskMove103), (EN.Certificate.SharedKeys.v05287, maskMove87), (EN.Certificate.SharedKeys.v05928, maskMove89), (EN.Certificate.SharedKeys.v05604, maskMove104), (EN.Certificate.SharedKeys.v06538, maskMove105), (EN.Certificate.SharedKeys.v08407, maskMove91), (EN.Certificate.SharedKeys.v08991, maskMove93), (EN.Certificate.SharedKeys.v06127, maskMove106), (EN.Certificate.SharedKeys.v06538, maskMove107), (EN.Certificate.SharedKeys.v08736, maskMove95), (EN.Certificate.SharedKeys.v08991, maskMove97), (EN.Certificate.SharedKeys.v09701, maskMove108), (EN.Certificate.SharedKeys.v10273, maskMove109), (EN.Certificate.SharedKeys.v10673, maskMove99), (EN.Certificate.SharedKeys.v10907, maskMove101)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (997501) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01214, maskMove85), (EN.Certificate.SharedKeys.v04014, maskMove102), (EN.Certificate.SharedKeys.v04295, maskMove103), (EN.Certificate.SharedKeys.v05287, maskMove87), (EN.Certificate.SharedKeys.v05928, maskMove89), (EN.Certificate.SharedKeys.v05604, maskMove104), (EN.Certificate.SharedKeys.v06538, maskMove105), (EN.Certificate.SharedKeys.v08407, maskMove91), (EN.Certificate.SharedKeys.v08991, maskMove93), (EN.Certificate.SharedKeys.v06127, maskMove106), (EN.Certificate.SharedKeys.v06538, maskMove107), (EN.Certificate.SharedKeys.v08736, maskMove95), (EN.Certificate.SharedKeys.v08991, maskMove97), (EN.Certificate.SharedKeys.v09701, maskMove108), (EN.Certificate.SharedKeys.v10273, maskMove109), (EN.Certificate.SharedKeys.v10673, maskMove99), (EN.Certificate.SharedKeys.v10907, maskMove101)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 19827
  destination := 6887
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150899
  destination := 39655
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 544115
  destination := 39655
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675187
  destination := 44007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068403
  destination := 39655
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199475
  destination := 44007
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591667
  destination := 43879
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1592691
  destination := 44007
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1706355
  destination := 44281
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1707379
  destination := 44283
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1722739
  destination := 44283
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1723763
  destination := 44287
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3411
  destination := 2419
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 19795
  destination := 2923
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134483
  destination := 6829
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 150867
  destination := 39527
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527699
  destination := 39523
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 658771
  destination := 43878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675155
  destination := 44006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051987
  destination := 6829
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1068371
  destination := 7085
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199443
  destination := 43879
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1592659
  destination := 43879
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1707347
  destination := 44281
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1723731
  destination := 44283
  witness := ⟨#[3, 1, 2, 5, 6, 4, 0], #[6, 1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 133459
  destination := 6821
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 149843
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 657747
  destination := 43814
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 674131
  destination := 43878
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1706323
  destination := 44280
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1722707
  destination := 44281
  witness := ⟨#[2, 3, 1, 6, 4, 5, 0], #[6, 2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (252247) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01209, maskMove0), (EN.Certificate.SharedKeys.v05139, maskMove1), (EN.Certificate.SharedKeys.v05604, maskMove2), (EN.Certificate.SharedKeys.v06127, maskMove3), (EN.Certificate.SharedKeys.v06538, maskMove4), (EN.Certificate.SharedKeys.v08251, maskMove5), (EN.Certificate.SharedKeys.v08407, maskMove6), (EN.Certificate.SharedKeys.v08736, maskMove7), (EN.Certificate.SharedKeys.v08991, maskMove8), (EN.Certificate.SharedKeys.v09582, maskMove9), (EN.Certificate.SharedKeys.v09701, maskMove10), (EN.Certificate.SharedKeys.v09701, maskMove11), (EN.Certificate.SharedKeys.v10273, maskMove12), (EN.Certificate.SharedKeys.v10389, maskMove13), (EN.Certificate.SharedKeys.v10673, maskMove14), (EN.Certificate.SharedKeys.v10673, maskMove15), (EN.Certificate.SharedKeys.v10907, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (252247) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01209, maskMove0), (EN.Certificate.SharedKeys.v05139, maskMove1), (EN.Certificate.SharedKeys.v05604, maskMove2), (EN.Certificate.SharedKeys.v06127, maskMove3), (EN.Certificate.SharedKeys.v06538, maskMove4), (EN.Certificate.SharedKeys.v08251, maskMove5), (EN.Certificate.SharedKeys.v08407, maskMove6), (EN.Certificate.SharedKeys.v08736, maskMove7), (EN.Certificate.SharedKeys.v08991, maskMove8), (EN.Certificate.SharedKeys.v09582, maskMove9), (EN.Certificate.SharedKeys.v09701, maskMove10), (EN.Certificate.SharedKeys.v09701, maskMove11), (EN.Certificate.SharedKeys.v10273, maskMove12), (EN.Certificate.SharedKeys.v10389, maskMove13), (EN.Certificate.SharedKeys.v10673, maskMove14), (EN.Certificate.SharedKeys.v10673, maskMove15), (EN.Certificate.SharedKeys.v10907, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-759121) 33554432, #[(⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00323, maskMove17), (EN.Certificate.SharedKeys.v00899, maskMove18), (EN.Certificate.SharedKeys.v01475, maskMove19), (EN.Certificate.SharedKeys.v01475, maskMove20), (EN.Certificate.SharedKeys.v02302, maskMove21), (EN.Certificate.SharedKeys.v02456, maskMove22), (EN.Certificate.SharedKeys.v02851, maskMove23), (EN.Certificate.SharedKeys.v02851, maskMove24), (EN.Certificate.SharedKeys.v03362, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (10219) 262144, #[(⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00316, maskMove26), (EN.Certificate.SharedKeys.v01133, maskMove27), (EN.Certificate.SharedKeys.v01475, maskMove19), (EN.Certificate.SharedKeys.v02059, maskMove28), (EN.Certificate.SharedKeys.v02302, maskMove21), (EN.Certificate.SharedKeys.v02597, maskMove29), (EN.Certificate.SharedKeys.v02851, maskMove23), (EN.Certificate.SharedKeys.v03116, maskMove30), (EN.Certificate.SharedKeys.v03362, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (10219) 262144, #[(⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6351721) 33554432, #[(⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00315, maskMove17), (EN.Certificate.SharedKeys.v01981, maskMove31), (EN.Certificate.SharedKeys.v02456, maskMove22), (EN.Certificate.SharedKeys.v02597, maskMove29), (EN.Certificate.SharedKeys.v02851, maskMove23), (EN.Certificate.SharedKeys.v02597, maskMove32), (EN.Certificate.SharedKeys.v02851, maskMove24), (EN.Certificate.SharedKeys.v03116, maskMove30), (EN.Certificate.SharedKeys.v03362, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-688859) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01138, maskMove33), (EN.Certificate.SharedKeys.v03976, maskMove34), (EN.Certificate.SharedKeys.v04263, maskMove35), (EN.Certificate.SharedKeys.v05224, maskMove36), (EN.Certificate.SharedKeys.v05892, maskMove37), (EN.Certificate.SharedKeys.v05506, maskMove2), (EN.Certificate.SharedKeys.v06419, maskMove4), (EN.Certificate.SharedKeys.v08353, maskMove6), (EN.Certificate.SharedKeys.v08924, maskMove8), (EN.Certificate.SharedKeys.v06096, maskMove38), (EN.Certificate.SharedKeys.v06447, maskMove39), (EN.Certificate.SharedKeys.v08687, maskMove40), (EN.Certificate.SharedKeys.v08945, maskMove41), (EN.Certificate.SharedKeys.v09632, maskMove42), (EN.Certificate.SharedKeys.v10234, maskMove43), (EN.Certificate.SharedKeys.v10631, maskMove14), (EN.Certificate.SharedKeys.v10880, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-408479) 8388608, #[(⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01129, maskMove33), (EN.Certificate.SharedKeys.v04912, maskMove44), (EN.Certificate.SharedKeys.v05224, maskMove36), (EN.Certificate.SharedKeys.v05245, maskMove45), (EN.Certificate.SharedKeys.v05892, maskMove37), (EN.Certificate.SharedKeys.v08237, maskMove46), (EN.Certificate.SharedKeys.v08353, maskMove6), (EN.Certificate.SharedKeys.v08666, maskMove7), (EN.Certificate.SharedKeys.v08924, maskMove8), (EN.Certificate.SharedKeys.v08249, maskMove47), (EN.Certificate.SharedKeys.v08687, maskMove40), (EN.Certificate.SharedKeys.v08367, maskMove48), (EN.Certificate.SharedKeys.v08945, maskMove41), (EN.Certificate.SharedKeys.v10362, maskMove13), (EN.Certificate.SharedKeys.v10631, maskMove14), (EN.Certificate.SharedKeys.v10645, maskMove15), (EN.Certificate.SharedKeys.v10880, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-62923) 2097152, #[(⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01133, maskMove33), (EN.Certificate.SharedKeys.v03989, maskMove49), (EN.Certificate.SharedKeys.v04263, maskMove35), (EN.Certificate.SharedKeys.v05245, maskMove45), (EN.Certificate.SharedKeys.v05892, maskMove37), (EN.Certificate.SharedKeys.v06077, maskMove3), (EN.Certificate.SharedKeys.v06419, maskMove4), (EN.Certificate.SharedKeys.v08666, maskMove7), (EN.Certificate.SharedKeys.v08924, maskMove8), (EN.Certificate.SharedKeys.v05527, maskMove50), (EN.Certificate.SharedKeys.v06447, maskMove39), (EN.Certificate.SharedKeys.v08367, maskMove48), (EN.Certificate.SharedKeys.v08945, maskMove41), (EN.Certificate.SharedKeys.v09646, maskMove51), (EN.Certificate.SharedKeys.v10234, maskMove43), (EN.Certificate.SharedKeys.v10645, maskMove15), (EN.Certificate.SharedKeys.v10880, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-234131) 4194304, #[(⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01128, maskMove33), (EN.Certificate.SharedKeys.v05076, maskMove1), (EN.Certificate.SharedKeys.v05506, maskMove2), (EN.Certificate.SharedKeys.v06077, maskMove3), (EN.Certificate.SharedKeys.v06419, maskMove4), (EN.Certificate.SharedKeys.v08237, maskMove46), (EN.Certificate.SharedKeys.v08353, maskMove6), (EN.Certificate.SharedKeys.v08666, maskMove7), (EN.Certificate.SharedKeys.v08924, maskMove8), (EN.Certificate.SharedKeys.v09521, maskMove9), (EN.Certificate.SharedKeys.v09632, maskMove42), (EN.Certificate.SharedKeys.v09646, maskMove51), (EN.Certificate.SharedKeys.v10234, maskMove43), (EN.Certificate.SharedKeys.v10362, maskMove13), (EN.Certificate.SharedKeys.v10631, maskMove14), (EN.Certificate.SharedKeys.v10645, maskMove15), (EN.Certificate.SharedKeys.v10880, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2019157) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01127, maskMove33), (EN.Certificate.SharedKeys.v05104, maskMove52), (EN.Certificate.SharedKeys.v06096, maskMove38), (EN.Certificate.SharedKeys.v05527, maskMove50), (EN.Certificate.SharedKeys.v06447, maskMove39), (EN.Certificate.SharedKeys.v08249, maskMove47), (EN.Certificate.SharedKeys.v08687, maskMove40), (EN.Certificate.SharedKeys.v08367, maskMove48), (EN.Certificate.SharedKeys.v08945, maskMove41), (EN.Certificate.SharedKeys.v09521, maskMove9), (EN.Certificate.SharedKeys.v09632, maskMove42), (EN.Certificate.SharedKeys.v09646, maskMove51), (EN.Certificate.SharedKeys.v10234, maskMove43), (EN.Certificate.SharedKeys.v10362, maskMove13), (EN.Certificate.SharedKeys.v10631, maskMove14), (EN.Certificate.SharedKeys.v10645, maskMove15), (EN.Certificate.SharedKeys.v10880, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (408691) 67108864, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04913, maskMove53), (EN.Certificate.SharedKeys.v16231, maskMove54), (EN.Certificate.SharedKeys.v16876, maskMove55), (EN.Certificate.SharedKeys.v16876, maskMove56), (EN.Certificate.SharedKeys.v18375, maskMove57), (EN.Certificate.SharedKeys.v18084, maskMove58), (EN.Certificate.SharedKeys.v18843, maskMove59), (EN.Certificate.SharedKeys.v21859, maskMove60), (EN.Certificate.SharedKeys.v22501, maskMove61), (EN.Certificate.SharedKeys.v18084, maskMove62), (EN.Certificate.SharedKeys.v21859, maskMove63), (EN.Certificate.SharedKeys.v18843, maskMove64), (EN.Certificate.SharedKeys.v22501, maskMove65), (EN.Certificate.SharedKeys.v25648, maskMove66), (EN.Certificate.SharedKeys.v25794, maskMove67), (EN.Certificate.SharedKeys.v25794, maskMove68), (EN.Certificate.SharedKeys.v26467, maskMove69), (EN.Certificate.SharedKeys.v21773, maskMove70), (EN.Certificate.SharedKeys.v21870, maskMove71), (EN.Certificate.SharedKeys.v21870, maskMove72), (EN.Certificate.SharedKeys.v22508, maskMove73), (EN.Certificate.SharedKeys.v25744, maskMove74), (EN.Certificate.SharedKeys.v25799, maskMove75), (EN.Certificate.SharedKeys.v26435, maskMove76), (EN.Certificate.SharedKeys.v26473, maskMove77), (EN.Certificate.SharedKeys.v25744, maskMove78), (EN.Certificate.SharedKeys.v26435, maskMove79), (EN.Certificate.SharedKeys.v25799, maskMove80), (EN.Certificate.SharedKeys.v26473, maskMove81), (EN.Certificate.SharedKeys.v27324, maskMove82), (EN.Certificate.SharedKeys.v27362, maskMove83), (EN.Certificate.SharedKeys.v27362, maskMove84), (EN.Certificate.SharedKeys.v27389, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (12961) 67108864, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04912, maskMove53), (EN.Certificate.SharedKeys.v16233, maskMove86), (EN.Certificate.SharedKeys.v16876, maskMove55), (EN.Certificate.SharedKeys.v16883, maskMove87), (EN.Certificate.SharedKeys.v18375, maskMove57), (EN.Certificate.SharedKeys.v18087, maskMove88), (EN.Certificate.SharedKeys.v18843, maskMove59), (EN.Certificate.SharedKeys.v21862, maskMove89), (EN.Certificate.SharedKeys.v22501, maskMove61), (EN.Certificate.SharedKeys.v21767, maskMove90), (EN.Certificate.SharedKeys.v21859, maskMove63), (EN.Certificate.SharedKeys.v21862, maskMove91), (EN.Certificate.SharedKeys.v22501, maskMove65), (EN.Certificate.SharedKeys.v25739, maskMove92), (EN.Certificate.SharedKeys.v25794, maskMove67), (EN.Certificate.SharedKeys.v26429, maskMove93), (EN.Certificate.SharedKeys.v26467, maskMove69), (EN.Certificate.SharedKeys.v18094, maskMove94), (EN.Certificate.SharedKeys.v21870, maskMove71), (EN.Certificate.SharedKeys.v18849, maskMove95), (EN.Certificate.SharedKeys.v22508, maskMove73), (EN.Certificate.SharedKeys.v25652, maskMove96), (EN.Certificate.SharedKeys.v25799, maskMove75), (EN.Certificate.SharedKeys.v25807, maskMove97), (EN.Certificate.SharedKeys.v26473, maskMove77), (EN.Certificate.SharedKeys.v25752, maskMove98), (EN.Certificate.SharedKeys.v26435, maskMove79), (EN.Certificate.SharedKeys.v25807, maskMove99), (EN.Certificate.SharedKeys.v26473, maskMove81), (EN.Certificate.SharedKeys.v27326, maskMove100), (EN.Certificate.SharedKeys.v27362, maskMove83), (EN.Certificate.SharedKeys.v27367, maskMove101), (EN.Certificate.SharedKeys.v27389, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (12961) 67108864, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04912, maskMove53), (EN.Certificate.SharedKeys.v16233, maskMove86), (EN.Certificate.SharedKeys.v16876, maskMove55), (EN.Certificate.SharedKeys.v16883, maskMove87), (EN.Certificate.SharedKeys.v18375, maskMove57), (EN.Certificate.SharedKeys.v18087, maskMove88), (EN.Certificate.SharedKeys.v18843, maskMove59), (EN.Certificate.SharedKeys.v21862, maskMove89), (EN.Certificate.SharedKeys.v22501, maskMove61), (EN.Certificate.SharedKeys.v21767, maskMove90), (EN.Certificate.SharedKeys.v21859, maskMove63), (EN.Certificate.SharedKeys.v21862, maskMove91), (EN.Certificate.SharedKeys.v22501, maskMove65), (EN.Certificate.SharedKeys.v25739, maskMove92), (EN.Certificate.SharedKeys.v25794, maskMove67), (EN.Certificate.SharedKeys.v26429, maskMove93), (EN.Certificate.SharedKeys.v26467, maskMove69), (EN.Certificate.SharedKeys.v18094, maskMove94), (EN.Certificate.SharedKeys.v21870, maskMove71), (EN.Certificate.SharedKeys.v18849, maskMove95), (EN.Certificate.SharedKeys.v22508, maskMove73), (EN.Certificate.SharedKeys.v25652, maskMove96), (EN.Certificate.SharedKeys.v25799, maskMove75), (EN.Certificate.SharedKeys.v25807, maskMove97), (EN.Certificate.SharedKeys.v26473, maskMove77), (EN.Certificate.SharedKeys.v25752, maskMove98), (EN.Certificate.SharedKeys.v26435, maskMove79), (EN.Certificate.SharedKeys.v25807, maskMove99), (EN.Certificate.SharedKeys.v26473, maskMove81), (EN.Certificate.SharedKeys.v27326, maskMove100), (EN.Certificate.SharedKeys.v27362, maskMove83), (EN.Certificate.SharedKeys.v27367, maskMove101), (EN.Certificate.SharedKeys.v27389, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-418113) 33554432, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04911, maskMove53), (EN.Certificate.SharedKeys.v17925, maskMove102), (EN.Certificate.SharedKeys.v18084, maskMove58), (EN.Certificate.SharedKeys.v18087, maskMove88), (EN.Certificate.SharedKeys.v18843, maskMove59), (EN.Certificate.SharedKeys.v21767, maskMove103), (EN.Certificate.SharedKeys.v21859, maskMove60), (EN.Certificate.SharedKeys.v21862, maskMove89), (EN.Certificate.SharedKeys.v22501, maskMove61), (EN.Certificate.SharedKeys.v25621, maskMove104), (EN.Certificate.SharedKeys.v25648, maskMove66), (EN.Certificate.SharedKeys.v25739, maskMove92), (EN.Certificate.SharedKeys.v25794, maskMove67), (EN.Certificate.SharedKeys.v25739, maskMove105), (EN.Certificate.SharedKeys.v25794, maskMove68), (EN.Certificate.SharedKeys.v26429, maskMove93), (EN.Certificate.SharedKeys.v26467, maskMove69), (EN.Certificate.SharedKeys.v25625, maskMove106), (EN.Certificate.SharedKeys.v25744, maskMove74), (EN.Certificate.SharedKeys.v25652, maskMove96), (EN.Certificate.SharedKeys.v25799, maskMove75), (EN.Certificate.SharedKeys.v25752, maskMove107), (EN.Certificate.SharedKeys.v26435, maskMove76), (EN.Certificate.SharedKeys.v25807, maskMove97), (EN.Certificate.SharedKeys.v26473, maskMove77), (EN.Certificate.SharedKeys.v27297, maskMove108), (EN.Certificate.SharedKeys.v27324, maskMove82), (EN.Certificate.SharedKeys.v27326, maskMove100), (EN.Certificate.SharedKeys.v27362, maskMove83), (EN.Certificate.SharedKeys.v27326, maskMove109), (EN.Certificate.SharedKeys.v27362, maskMove84), (EN.Certificate.SharedKeys.v27367, maskMove101), (EN.Certificate.SharedKeys.v27389, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-418113) 33554432, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04911, maskMove53), (EN.Certificate.SharedKeys.v17925, maskMove102), (EN.Certificate.SharedKeys.v18084, maskMove58), (EN.Certificate.SharedKeys.v18087, maskMove88), (EN.Certificate.SharedKeys.v18843, maskMove59), (EN.Certificate.SharedKeys.v21767, maskMove103), (EN.Certificate.SharedKeys.v21859, maskMove60), (EN.Certificate.SharedKeys.v21862, maskMove89), (EN.Certificate.SharedKeys.v22501, maskMove61), (EN.Certificate.SharedKeys.v25621, maskMove104), (EN.Certificate.SharedKeys.v25648, maskMove66), (EN.Certificate.SharedKeys.v25739, maskMove92), (EN.Certificate.SharedKeys.v25794, maskMove67), (EN.Certificate.SharedKeys.v25739, maskMove105), (EN.Certificate.SharedKeys.v25794, maskMove68), (EN.Certificate.SharedKeys.v26429, maskMove93), (EN.Certificate.SharedKeys.v26467, maskMove69), (EN.Certificate.SharedKeys.v25625, maskMove106), (EN.Certificate.SharedKeys.v25744, maskMove74), (EN.Certificate.SharedKeys.v25652, maskMove96), (EN.Certificate.SharedKeys.v25799, maskMove75), (EN.Certificate.SharedKeys.v25752, maskMove107), (EN.Certificate.SharedKeys.v26435, maskMove76), (EN.Certificate.SharedKeys.v25807, maskMove97), (EN.Certificate.SharedKeys.v26473, maskMove77), (EN.Certificate.SharedKeys.v27297, maskMove108), (EN.Certificate.SharedKeys.v27324, maskMove82), (EN.Certificate.SharedKeys.v27326, maskMove100), (EN.Certificate.SharedKeys.v27362, maskMove83), (EN.Certificate.SharedKeys.v27326, maskMove109), (EN.Certificate.SharedKeys.v27362, maskMove84), (EN.Certificate.SharedKeys.v27367, maskMove101), (EN.Certificate.SharedKeys.v27389, maskMove85)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04448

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
  source := 1050963
  destination := 6821
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051987
  destination := 6829
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067347
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068371
  destination := 7085
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068403
  destination := 39655
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199443
  destination := 43879
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199475
  destination := 44007
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575251
  destination := 43814
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591635
  destination := 43815
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591667
  destination := 43879
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592659
  destination := 43879
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592691
  destination := 44007
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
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
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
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
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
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
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 19827
  destination := 6887
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 150899
  destination := 39655
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 544115
  destination := 39655
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 675187
  destination := 44007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1557695) 33554432, #[(⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04910, maskMove0), (EN.Certificate.SharedKeys.v17931, maskMove1), (EN.Certificate.SharedKeys.v21773, maskMove2), (EN.Certificate.SharedKeys.v18094, maskMove3), (EN.Certificate.SharedKeys.v21870, maskMove4), (EN.Certificate.SharedKeys.v18094, maskMove5), (EN.Certificate.SharedKeys.v21870, maskMove6), (EN.Certificate.SharedKeys.v18849, maskMove7), (EN.Certificate.SharedKeys.v22508, maskMove8), (EN.Certificate.SharedKeys.v25625, maskMove9), (EN.Certificate.SharedKeys.v25744, maskMove10), (EN.Certificate.SharedKeys.v25652, maskMove11), (EN.Certificate.SharedKeys.v25799, maskMove12), (EN.Certificate.SharedKeys.v25752, maskMove13), (EN.Certificate.SharedKeys.v26435, maskMove14), (EN.Certificate.SharedKeys.v25807, maskMove15), (EN.Certificate.SharedKeys.v26473, maskMove16), (EN.Certificate.SharedKeys.v25625, maskMove17), (EN.Certificate.SharedKeys.v25744, maskMove18), (EN.Certificate.SharedKeys.v25752, maskMove19), (EN.Certificate.SharedKeys.v26435, maskMove20), (EN.Certificate.SharedKeys.v25652, maskMove21), (EN.Certificate.SharedKeys.v25799, maskMove22), (EN.Certificate.SharedKeys.v25807, maskMove23), (EN.Certificate.SharedKeys.v26473, maskMove24), (EN.Certificate.SharedKeys.v27297, maskMove25), (EN.Certificate.SharedKeys.v27324, maskMove26), (EN.Certificate.SharedKeys.v27326, maskMove27), (EN.Certificate.SharedKeys.v27362, maskMove28), (EN.Certificate.SharedKeys.v27326, maskMove29), (EN.Certificate.SharedKeys.v27362, maskMove30), (EN.Certificate.SharedKeys.v27367, maskMove31), (EN.Certificate.SharedKeys.v27389, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-610269) 33554432, #[(⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00356, maskMove33), (EN.Certificate.SharedKeys.v00917, maskMove34), (EN.Certificate.SharedKeys.v01492, maskMove35), (EN.Certificate.SharedKeys.v01570, maskMove36), (EN.Certificate.SharedKeys.v02317, maskMove37), (EN.Certificate.SharedKeys.v02442, maskMove38), (EN.Certificate.SharedKeys.v02830, maskMove39), (EN.Certificate.SharedKeys.v02951, maskMove40), (EN.Certificate.SharedKeys.v03380, maskMove41)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1476209) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00346, maskMove33), (EN.Certificate.SharedKeys.v01154, maskMove42), (EN.Certificate.SharedKeys.v01492, maskMove35), (EN.Certificate.SharedKeys.v02078, maskMove43), (EN.Certificate.SharedKeys.v02317, maskMove37), (EN.Certificate.SharedKeys.v02576, maskMove44), (EN.Certificate.SharedKeys.v02830, maskMove39), (EN.Certificate.SharedKeys.v03134, maskMove45), (EN.Certificate.SharedKeys.v03380, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-110155) 4194304, #[(⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00343, maskMove33), (EN.Certificate.SharedKeys.v01196, maskMove46), (EN.Certificate.SharedKeys.v01570, maskMove36), (EN.Certificate.SharedKeys.v02078, maskMove43), (EN.Certificate.SharedKeys.v02317, maskMove37), (EN.Certificate.SharedKeys.v02652, maskMove47), (EN.Certificate.SharedKeys.v02951, maskMove40), (EN.Certificate.SharedKeys.v03134, maskMove45), (EN.Certificate.SharedKeys.v03380, maskMove41)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-923665) 16777216, #[(⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00342, maskMove33), (EN.Certificate.SharedKeys.v01872, maskMove48), (EN.Certificate.SharedKeys.v02442, maskMove38), (EN.Certificate.SharedKeys.v02576, maskMove44), (EN.Certificate.SharedKeys.v02830, maskMove39), (EN.Certificate.SharedKeys.v02652, maskMove47), (EN.Certificate.SharedKeys.v02951, maskMove40), (EN.Certificate.SharedKeys.v03134, maskMove45), (EN.Certificate.SharedKeys.v03380, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-701571) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01201, maskMove49), (EN.Certificate.SharedKeys.v04008, maskMove50), (EN.Certificate.SharedKeys.v04289, maskMove51), (EN.Certificate.SharedKeys.v05280, maskMove52), (EN.Certificate.SharedKeys.v05922, maskMove53), (EN.Certificate.SharedKeys.v05590, maskMove54), (EN.Certificate.SharedKeys.v06517, maskMove55), (EN.Certificate.SharedKeys.v08401, maskMove56), (EN.Certificate.SharedKeys.v08979, maskMove57), (EN.Certificate.SharedKeys.v06177, maskMove58), (EN.Certificate.SharedKeys.v06622, maskMove59), (EN.Certificate.SharedKeys.v08848, maskMove60), (EN.Certificate.SharedKeys.v09058, maskMove61), (EN.Certificate.SharedKeys.v09674, maskMove62), (EN.Certificate.SharedKeys.v10255, maskMove63), (EN.Certificate.SharedKeys.v10666, maskMove64), (EN.Certificate.SharedKeys.v10901, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1722505) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01192, maskMove49), (EN.Certificate.SharedKeys.v04919, maskMove66), (EN.Certificate.SharedKeys.v05280, maskMove52), (EN.Certificate.SharedKeys.v05378, maskMove67), (EN.Certificate.SharedKeys.v05922, maskMove53), (EN.Certificate.SharedKeys.v08244, maskMove68), (EN.Certificate.SharedKeys.v08401, maskMove56), (EN.Certificate.SharedKeys.v08722, maskMove69), (EN.Certificate.SharedKeys.v08979, maskMove57), (EN.Certificate.SharedKeys.v08304, maskMove70), (EN.Certificate.SharedKeys.v08848, maskMove60), (EN.Certificate.SharedKeys.v08448, maskMove71), (EN.Certificate.SharedKeys.v09058, maskMove61), (EN.Certificate.SharedKeys.v10383, maskMove72), (EN.Certificate.SharedKeys.v10666, maskMove64), (EN.Certificate.SharedKeys.v10715, maskMove73), (EN.Certificate.SharedKeys.v10901, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1394607) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01196, maskMove49), (EN.Certificate.SharedKeys.v04059, maskMove74), (EN.Certificate.SharedKeys.v04289, maskMove51), (EN.Certificate.SharedKeys.v05378, maskMove67), (EN.Certificate.SharedKeys.v05922, maskMove53), (EN.Certificate.SharedKeys.v06114, maskMove75), (EN.Certificate.SharedKeys.v06517, maskMove55), (EN.Certificate.SharedKeys.v08722, maskMove69), (EN.Certificate.SharedKeys.v08979, maskMove57), (EN.Certificate.SharedKeys.v05653, maskMove76), (EN.Certificate.SharedKeys.v06622, maskMove59), (EN.Certificate.SharedKeys.v08448, maskMove71), (EN.Certificate.SharedKeys.v09058, maskMove61), (EN.Certificate.SharedKeys.v09714, maskMove77), (EN.Certificate.SharedKeys.v10255, maskMove63), (EN.Certificate.SharedKeys.v10715, maskMove73), (EN.Certificate.SharedKeys.v10901, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (221793) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01191, maskMove49), (EN.Certificate.SharedKeys.v05118, maskMove78), (EN.Certificate.SharedKeys.v05590, maskMove54), (EN.Certificate.SharedKeys.v06114, maskMove75), (EN.Certificate.SharedKeys.v06517, maskMove55), (EN.Certificate.SharedKeys.v08244, maskMove68), (EN.Certificate.SharedKeys.v08401, maskMove56), (EN.Certificate.SharedKeys.v08722, maskMove69), (EN.Certificate.SharedKeys.v08979, maskMove57), (EN.Certificate.SharedKeys.v09542, maskMove79), (EN.Certificate.SharedKeys.v09674, maskMove62), (EN.Certificate.SharedKeys.v09714, maskMove77), (EN.Certificate.SharedKeys.v10255, maskMove63), (EN.Certificate.SharedKeys.v10383, maskMove72), (EN.Certificate.SharedKeys.v10666, maskMove64), (EN.Certificate.SharedKeys.v10715, maskMove73), (EN.Certificate.SharedKeys.v10901, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5124565) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01190, maskMove49), (EN.Certificate.SharedKeys.v05188, maskMove80), (EN.Certificate.SharedKeys.v06177, maskMove58), (EN.Certificate.SharedKeys.v05653, maskMove76), (EN.Certificate.SharedKeys.v06622, maskMove59), (EN.Certificate.SharedKeys.v08304, maskMove70), (EN.Certificate.SharedKeys.v08848, maskMove60), (EN.Certificate.SharedKeys.v08448, maskMove71), (EN.Certificate.SharedKeys.v09058, maskMove61), (EN.Certificate.SharedKeys.v09542, maskMove79), (EN.Certificate.SharedKeys.v09674, maskMove62), (EN.Certificate.SharedKeys.v09714, maskMove77), (EN.Certificate.SharedKeys.v10255, maskMove63), (EN.Certificate.SharedKeys.v10383, maskMove72), (EN.Certificate.SharedKeys.v10666, maskMove64), (EN.Certificate.SharedKeys.v10715, maskMove73), (EN.Certificate.SharedKeys.v10901, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (165865) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01159, maskMove49), (EN.Certificate.SharedKeys.v03983, maskMove50), (EN.Certificate.SharedKeys.v04269, maskMove81), (EN.Certificate.SharedKeys.v05238, maskMove52), (EN.Certificate.SharedKeys.v05898, maskMove82), (EN.Certificate.SharedKeys.v05513, maskMove54), (EN.Certificate.SharedKeys.v06426, maskMove55), (EN.Certificate.SharedKeys.v08360, maskMove56), (EN.Certificate.SharedKeys.v08931, maskMove57), (EN.Certificate.SharedKeys.v06089, maskMove58), (EN.Certificate.SharedKeys.v06440, maskMove59), (EN.Certificate.SharedKeys.v08694, maskMove60), (EN.Certificate.SharedKeys.v08952, maskMove61), (EN.Certificate.SharedKeys.v09625, maskMove62), (EN.Certificate.SharedKeys.v10227, maskMove63), (EN.Certificate.SharedKeys.v10638, maskMove64), (EN.Certificate.SharedKeys.v10887, maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-65201) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01154, maskMove49), (EN.Certificate.SharedKeys.v03995, maskMove74), (EN.Certificate.SharedKeys.v04269, maskMove81), (EN.Certificate.SharedKeys.v05252, maskMove67), (EN.Certificate.SharedKeys.v05898, maskMove82), (EN.Certificate.SharedKeys.v06083, maskMove75), (EN.Certificate.SharedKeys.v06426, maskMove55), (EN.Certificate.SharedKeys.v08673, maskMove69), (EN.Certificate.SharedKeys.v08931, maskMove57), (EN.Certificate.SharedKeys.v05520, maskMove76), (EN.Certificate.SharedKeys.v06440, maskMove59), (EN.Certificate.SharedKeys.v08374, maskMove71), (EN.Certificate.SharedKeys.v08952, maskMove61), (EN.Certificate.SharedKeys.v09639, maskMove77), (EN.Certificate.SharedKeys.v10227, maskMove63), (EN.Certificate.SharedKeys.v10652, maskMove73), (EN.Certificate.SharedKeys.v10887, maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1202239) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01150, maskMove49), (EN.Certificate.SharedKeys.v04918, maskMove83), (EN.Certificate.SharedKeys.v05238, maskMove52), (EN.Certificate.SharedKeys.v05252, maskMove67), (EN.Certificate.SharedKeys.v05898, maskMove82), (EN.Certificate.SharedKeys.v08242, maskMove84), (EN.Certificate.SharedKeys.v08360, maskMove56), (EN.Certificate.SharedKeys.v08673, maskMove69), (EN.Certificate.SharedKeys.v08931, maskMove57), (EN.Certificate.SharedKeys.v08256, maskMove70), (EN.Certificate.SharedKeys.v08694, maskMove60), (EN.Certificate.SharedKeys.v08374, maskMove71), (EN.Certificate.SharedKeys.v08952, maskMove61), (EN.Certificate.SharedKeys.v10369, maskMove72), (EN.Certificate.SharedKeys.v10638, maskMove64), (EN.Certificate.SharedKeys.v10652, maskMove73), (EN.Certificate.SharedKeys.v10887, maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-147039) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01149, maskMove49), (EN.Certificate.SharedKeys.v05083, maskMove78), (EN.Certificate.SharedKeys.v05513, maskMove54), (EN.Certificate.SharedKeys.v06083, maskMove75), (EN.Certificate.SharedKeys.v06426, maskMove55), (EN.Certificate.SharedKeys.v08242, maskMove84), (EN.Certificate.SharedKeys.v08360, maskMove56), (EN.Certificate.SharedKeys.v08673, maskMove69), (EN.Certificate.SharedKeys.v08931, maskMove57), (EN.Certificate.SharedKeys.v09514, maskMove79), (EN.Certificate.SharedKeys.v09625, maskMove62), (EN.Certificate.SharedKeys.v09639, maskMove77), (EN.Certificate.SharedKeys.v10227, maskMove63), (EN.Certificate.SharedKeys.v10369, maskMove72), (EN.Certificate.SharedKeys.v10638, maskMove64), (EN.Certificate.SharedKeys.v10652, maskMove73), (EN.Certificate.SharedKeys.v10887, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-804623) 16777216, #[(⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01148, maskMove49), (EN.Certificate.SharedKeys.v05090, maskMove80), (EN.Certificate.SharedKeys.v06089, maskMove58), (EN.Certificate.SharedKeys.v05520, maskMove76), (EN.Certificate.SharedKeys.v06440, maskMove59), (EN.Certificate.SharedKeys.v08256, maskMove70), (EN.Certificate.SharedKeys.v08694, maskMove60), (EN.Certificate.SharedKeys.v08374, maskMove71), (EN.Certificate.SharedKeys.v08952, maskMove61), (EN.Certificate.SharedKeys.v09514, maskMove79), (EN.Certificate.SharedKeys.v09625, maskMove62), (EN.Certificate.SharedKeys.v09639, maskMove77), (EN.Certificate.SharedKeys.v10227, maskMove63), (EN.Certificate.SharedKeys.v10369, maskMove72), (EN.Certificate.SharedKeys.v10638, maskMove64), (EN.Certificate.SharedKeys.v10652, maskMove73), (EN.Certificate.SharedKeys.v10887, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1525753) 67108864, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04920, maskMove85), (EN.Certificate.SharedKeys.v16232, maskMove86), (EN.Certificate.SharedKeys.v16878, maskMove87), (EN.Certificate.SharedKeys.v16882, maskMove88), (EN.Certificate.SharedKeys.v18377, maskMove89), (EN.Certificate.SharedKeys.v18086, maskMove90), (EN.Certificate.SharedKeys.v18844, maskMove91), (EN.Certificate.SharedKeys.v21861, maskMove92), (EN.Certificate.SharedKeys.v22502, maskMove93), (EN.Certificate.SharedKeys.v18093, maskMove94), (EN.Certificate.SharedKeys.v21869, maskMove95), (EN.Certificate.SharedKeys.v18848, maskMove96), (EN.Certificate.SharedKeys.v22507, maskMove97), (EN.Certificate.SharedKeys.v25649, maskMove98), (EN.Certificate.SharedKeys.v25795, maskMove99), (EN.Certificate.SharedKeys.v25803, maskMove100), (EN.Certificate.SharedKeys.v26468, maskMove101), (EN.Certificate.SharedKeys.v21775, maskMove2), (EN.Certificate.SharedKeys.v21873, maskMove4), (EN.Certificate.SharedKeys.v21891, maskMove6), (EN.Certificate.SharedKeys.v22512, maskMove8), (EN.Certificate.SharedKeys.v25745, maskMove10), (EN.Certificate.SharedKeys.v25800, maskMove12), (EN.Certificate.SharedKeys.v26436, maskMove14), (EN.Certificate.SharedKeys.v26474, maskMove16), (EN.Certificate.SharedKeys.v25778, maskMove18), (EN.Certificate.SharedKeys.v26456, maskMove20), (EN.Certificate.SharedKeys.v25833, maskMove22), (EN.Certificate.SharedKeys.v26494, maskMove24), (EN.Certificate.SharedKeys.v27325, maskMove26), (EN.Certificate.SharedKeys.v27363, maskMove28), (EN.Certificate.SharedKeys.v27366, maskMove30), (EN.Certificate.SharedKeys.v27390, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04464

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
  source := 3411
  destination := 2419
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3443
  destination := 2923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 134483
  destination := 6829
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134515
  destination := 7085
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  source := 527699
  destination := 39523
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527731
  destination := 39527
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 658771
  destination := 43878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658803
  destination := 43879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1051987
  destination := 6829
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052019
  destination := 39527
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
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
  source := 1183059
  destination := 43815
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183091
  destination := 43879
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
  source := 1576275
  destination := 43878
  witness := ⟨#[3, 2, 0, 6, 5, 4, 1], #[2, 6, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576307
  destination := 44006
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
  source := 1707347
  destination := 44281
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707379
  destination := 44283
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 18771
  destination := 2419
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18803
  destination := 2923
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149843
  destination := 39523
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149875
  destination := 39527
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543059
  destination := 6829
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543091
  destination := 7085
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674131
  destination := 43878
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674163
  destination := 43879
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067347
  destination := 6829
  witness := ⟨#[3, 1, 0, 6, 5, 2, 4], #[2, 1, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067379
  destination := 39527
  witness := ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198419
  destination := 43878
  witness := ⟨#[3, 0, 2, 5, 6, 4, 1], #[1, 6, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198451
  destination := 44006
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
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
  source := 1722707
  destination := 44281
  witness := ⟨#[2, 3, 1, 6, 4, 5, 0], #[6, 2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722739
  destination := 44283
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133459
  destination := 6821
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133491
  destination := 6829
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657747
  destination := 43814
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657779
  destination := 43815
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182035
  destination := 43814
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182067
  destination := 43878
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706323
  destination := 44280
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706355
  destination := 44281
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526675
  destination := 6821
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526707
  destination := 6829
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575251
  destination := 43814
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575283
  destination := 43878
  witness := ⟨#[2, 3, 0, 6, 4, 5, 1], #[2, 6, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050963
  destination := 6821
  witness := ⟨#[3, 0, 1, 5, 6, 2, 4], #[1, 2, 5, 0, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050995
  destination := 39523
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 2419
  destination := 2419
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-105053) 16777216, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04919, maskMove0), (EN.Certificate.SharedKeys.v16234, maskMove1), (EN.Certificate.SharedKeys.v16878, maskMove2), (EN.Certificate.SharedKeys.v16886, maskMove3), (EN.Certificate.SharedKeys.v18377, maskMove4), (EN.Certificate.SharedKeys.v18088, maskMove5), (EN.Certificate.SharedKeys.v18844, maskMove6), (EN.Certificate.SharedKeys.v21863, maskMove7), (EN.Certificate.SharedKeys.v22502, maskMove8), (EN.Certificate.SharedKeys.v21772, maskMove9), (EN.Certificate.SharedKeys.v21869, maskMove10), (EN.Certificate.SharedKeys.v21889, maskMove11), (EN.Certificate.SharedKeys.v22507, maskMove12), (EN.Certificate.SharedKeys.v25740, maskMove13), (EN.Certificate.SharedKeys.v25795, maskMove14), (EN.Certificate.SharedKeys.v26430, maskMove15), (EN.Certificate.SharedKeys.v26468, maskMove16), (EN.Certificate.SharedKeys.v18096, maskMove17), (EN.Certificate.SharedKeys.v21873, maskMove18), (EN.Certificate.SharedKeys.v18852, maskMove19), (EN.Certificate.SharedKeys.v22512, maskMove20), (EN.Certificate.SharedKeys.v25653, maskMove21), (EN.Certificate.SharedKeys.v25800, maskMove22), (EN.Certificate.SharedKeys.v25809, maskMove23), (EN.Certificate.SharedKeys.v26474, maskMove24), (EN.Certificate.SharedKeys.v25779, maskMove25), (EN.Certificate.SharedKeys.v26456, maskMove26), (EN.Certificate.SharedKeys.v25834, maskMove27), (EN.Certificate.SharedKeys.v26494, maskMove28), (EN.Certificate.SharedKeys.v27327, maskMove29), (EN.Certificate.SharedKeys.v27363, maskMove30), (EN.Certificate.SharedKeys.v27369, maskMove31), (EN.Certificate.SharedKeys.v27390, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1570191) 67108864, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04918, maskMove0), (EN.Certificate.SharedKeys.v16241, maskMove33), (EN.Certificate.SharedKeys.v16882, maskMove34), (EN.Certificate.SharedKeys.v16886, maskMove3), (EN.Certificate.SharedKeys.v18377, maskMove4), (EN.Certificate.SharedKeys.v21768, maskMove35), (EN.Certificate.SharedKeys.v21861, maskMove36), (EN.Certificate.SharedKeys.v21863, maskMove7), (EN.Certificate.SharedKeys.v22502, maskMove8), (EN.Certificate.SharedKeys.v18110, maskMove37), (EN.Certificate.SharedKeys.v18848, maskMove38), (EN.Certificate.SharedKeys.v21889, maskMove11), (EN.Certificate.SharedKeys.v22507, maskMove12), (EN.Certificate.SharedKeys.v25748, maskMove39), (EN.Certificate.SharedKeys.v25803, maskMove40), (EN.Certificate.SharedKeys.v26430, maskMove15), (EN.Certificate.SharedKeys.v26468, maskMove16), (EN.Certificate.SharedKeys.v18111, maskMove41), (EN.Certificate.SharedKeys.v21891, maskMove42), (EN.Certificate.SharedKeys.v18852, maskMove19), (EN.Certificate.SharedKeys.v22512, maskMove20), (EN.Certificate.SharedKeys.v25754, maskMove43), (EN.Certificate.SharedKeys.v26436, maskMove44), (EN.Certificate.SharedKeys.v25809, maskMove23), (EN.Certificate.SharedKeys.v26474, maskMove24), (EN.Certificate.SharedKeys.v25665, maskMove45), (EN.Certificate.SharedKeys.v25833, maskMove46), (EN.Certificate.SharedKeys.v25834, maskMove27), (EN.Certificate.SharedKeys.v26494, maskMove28), (EN.Certificate.SharedKeys.v27333, maskMove47), (EN.Certificate.SharedKeys.v27366, maskMove48), (EN.Certificate.SharedKeys.v27369, maskMove31), (EN.Certificate.SharedKeys.v27390, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-306615) 33554432, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04917, maskMove0), (EN.Certificate.SharedKeys.v17926, maskMove49), (EN.Certificate.SharedKeys.v18086, maskMove50), (EN.Certificate.SharedKeys.v18088, maskMove5), (EN.Certificate.SharedKeys.v18844, maskMove6), (EN.Certificate.SharedKeys.v21768, maskMove35), (EN.Certificate.SharedKeys.v21861, maskMove36), (EN.Certificate.SharedKeys.v21863, maskMove7), (EN.Certificate.SharedKeys.v22502, maskMove8), (EN.Certificate.SharedKeys.v25622, maskMove51), (EN.Certificate.SharedKeys.v25649, maskMove52), (EN.Certificate.SharedKeys.v25740, maskMove13), (EN.Certificate.SharedKeys.v25795, maskMove14), (EN.Certificate.SharedKeys.v25748, maskMove39), (EN.Certificate.SharedKeys.v25803, maskMove40), (EN.Certificate.SharedKeys.v26430, maskMove15), (EN.Certificate.SharedKeys.v26468, maskMove16), (EN.Certificate.SharedKeys.v25626, maskMove53), (EN.Certificate.SharedKeys.v25745, maskMove54), (EN.Certificate.SharedKeys.v25653, maskMove21), (EN.Certificate.SharedKeys.v25800, maskMove22), (EN.Certificate.SharedKeys.v25754, maskMove43), (EN.Certificate.SharedKeys.v26436, maskMove44), (EN.Certificate.SharedKeys.v25809, maskMove23), (EN.Certificate.SharedKeys.v26474, maskMove24), (EN.Certificate.SharedKeys.v27298, maskMove55), (EN.Certificate.SharedKeys.v27325, maskMove56), (EN.Certificate.SharedKeys.v27327, maskMove29), (EN.Certificate.SharedKeys.v27363, maskMove30), (EN.Certificate.SharedKeys.v27333, maskMove47), (EN.Certificate.SharedKeys.v27366, maskMove48), (EN.Certificate.SharedKeys.v27369, maskMove31), (EN.Certificate.SharedKeys.v27390, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-14253) 67108864, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04916, maskMove0), (EN.Certificate.SharedKeys.v17930, maskMove57), (EN.Certificate.SharedKeys.v18093, maskMove58), (EN.Certificate.SharedKeys.v21772, maskMove9), (EN.Certificate.SharedKeys.v21869, maskMove10), (EN.Certificate.SharedKeys.v18110, maskMove37), (EN.Certificate.SharedKeys.v18848, maskMove38), (EN.Certificate.SharedKeys.v21889, maskMove11), (EN.Certificate.SharedKeys.v22507, maskMove12), (EN.Certificate.SharedKeys.v25622, maskMove51), (EN.Certificate.SharedKeys.v25649, maskMove52), (EN.Certificate.SharedKeys.v25740, maskMove13), (EN.Certificate.SharedKeys.v25795, maskMove14), (EN.Certificate.SharedKeys.v25748, maskMove39), (EN.Certificate.SharedKeys.v25803, maskMove40), (EN.Certificate.SharedKeys.v26430, maskMove15), (EN.Certificate.SharedKeys.v26468, maskMove16), (EN.Certificate.SharedKeys.v25638, maskMove59), (EN.Certificate.SharedKeys.v25778, maskMove60), (EN.Certificate.SharedKeys.v25779, maskMove25), (EN.Certificate.SharedKeys.v26456, maskMove26), (EN.Certificate.SharedKeys.v25665, maskMove45), (EN.Certificate.SharedKeys.v25833, maskMove46), (EN.Certificate.SharedKeys.v25834, maskMove27), (EN.Certificate.SharedKeys.v26494, maskMove28), (EN.Certificate.SharedKeys.v27298, maskMove55), (EN.Certificate.SharedKeys.v27325, maskMove56), (EN.Certificate.SharedKeys.v27327, maskMove29), (EN.Certificate.SharedKeys.v27363, maskMove30), (EN.Certificate.SharedKeys.v27333, maskMove47), (EN.Certificate.SharedKeys.v27366, maskMove48), (EN.Certificate.SharedKeys.v27369, maskMove31), (EN.Certificate.SharedKeys.v27390, maskMove32)]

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
  replayPatternAt 4 ⟨691, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-686377) 33554432, #[(⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04915, maskMove0), (EN.Certificate.SharedKeys.v17933, maskMove61), (EN.Certificate.SharedKeys.v21775, maskMove62), (EN.Certificate.SharedKeys.v18096, maskMove17), (EN.Certificate.SharedKeys.v21873, maskMove18), (EN.Certificate.SharedKeys.v18111, maskMove41), (EN.Certificate.SharedKeys.v21891, maskMove42), (EN.Certificate.SharedKeys.v18852, maskMove19), (EN.Certificate.SharedKeys.v22512, maskMove20), (EN.Certificate.SharedKeys.v25626, maskMove53), (EN.Certificate.SharedKeys.v25745, maskMove54), (EN.Certificate.SharedKeys.v25653, maskMove21), (EN.Certificate.SharedKeys.v25800, maskMove22), (EN.Certificate.SharedKeys.v25754, maskMove43), (EN.Certificate.SharedKeys.v26436, maskMove44), (EN.Certificate.SharedKeys.v25809, maskMove23), (EN.Certificate.SharedKeys.v26474, maskMove24), (EN.Certificate.SharedKeys.v25638, maskMove59), (EN.Certificate.SharedKeys.v25778, maskMove60), (EN.Certificate.SharedKeys.v25779, maskMove25), (EN.Certificate.SharedKeys.v26456, maskMove26), (EN.Certificate.SharedKeys.v25665, maskMove45), (EN.Certificate.SharedKeys.v25833, maskMove46), (EN.Certificate.SharedKeys.v25834, maskMove27), (EN.Certificate.SharedKeys.v26494, maskMove28), (EN.Certificate.SharedKeys.v27298, maskMove55), (EN.Certificate.SharedKeys.v27325, maskMove56), (EN.Certificate.SharedKeys.v27327, maskMove29), (EN.Certificate.SharedKeys.v27363, maskMove30), (EN.Certificate.SharedKeys.v27333, maskMove47), (EN.Certificate.SharedKeys.v27366, maskMove48), (EN.Certificate.SharedKeys.v27369, maskMove31), (EN.Certificate.SharedKeys.v27390, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (12777) 4194304, #[(⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00434, maskMove63), (EN.Certificate.SharedKeys.v01235, maskMove64), (EN.Certificate.SharedKeys.v01649, maskMove65), (EN.Certificate.SharedKeys.v02175, maskMove66), (EN.Certificate.SharedKeys.v02382, maskMove67), (EN.Certificate.SharedKeys.v02686, maskMove68), (EN.Certificate.SharedKeys.v02990, maskMove69), (EN.Certificate.SharedKeys.v03252, maskMove70), (EN.Certificate.SharedKeys.v03498, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (12777) 4194304, #[(⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (389173) 16777216, #[(⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00441, maskMove72), (EN.Certificate.SharedKeys.v00979, maskMove73), (EN.Certificate.SharedKeys.v01649, maskMove65), (EN.Certificate.SharedKeys.v01649, maskMove74), (EN.Certificate.SharedKeys.v02382, maskMove67), (EN.Certificate.SharedKeys.v02483, maskMove75), (EN.Certificate.SharedKeys.v02990, maskMove69), (EN.Certificate.SharedKeys.v02990, maskMove76), (EN.Certificate.SharedKeys.v03498, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1915925) 67108864, #[(⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00433, maskMove72), (EN.Certificate.SharedKeys.v01891, maskMove77), (EN.Certificate.SharedKeys.v02483, maskMove75), (EN.Certificate.SharedKeys.v02686, maskMove68), (EN.Certificate.SharedKeys.v02990, maskMove69), (EN.Certificate.SharedKeys.v02686, maskMove78), (EN.Certificate.SharedKeys.v02990, maskMove76), (EN.Certificate.SharedKeys.v03252, maskMove70), (EN.Certificate.SharedKeys.v03498, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-8892905) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01226, maskMove79), (EN.Certificate.SharedKeys.v04925, maskMove80), (EN.Certificate.SharedKeys.v05294, maskMove81), (EN.Certificate.SharedKeys.v05350, maskMove82), (EN.Certificate.SharedKeys.v05938, maskMove83), (EN.Certificate.SharedKeys.v08265, maskMove84), (EN.Certificate.SharedKeys.v08414, maskMove85), (EN.Certificate.SharedKeys.v08743, maskMove86), (EN.Certificate.SharedKeys.v08998, maskMove87), (EN.Certificate.SharedKeys.v08282, maskMove88), (EN.Certificate.SharedKeys.v08778, maskMove89), (EN.Certificate.SharedKeys.v08427, maskMove90), (EN.Certificate.SharedKeys.v09017, maskMove91), (EN.Certificate.SharedKeys.v10395, maskMove92), (EN.Certificate.SharedKeys.v10680, maskMove93), (EN.Certificate.SharedKeys.v10694, maskMove94), (EN.Certificate.SharedKeys.v10913, maskMove95)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4887577) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01235, maskMove79), (EN.Certificate.SharedKeys.v04020, maskMove96), (EN.Certificate.SharedKeys.v04305, maskMove97), (EN.Certificate.SharedKeys.v05294, maskMove81), (EN.Certificate.SharedKeys.v05938, maskMove83), (EN.Certificate.SharedKeys.v05597, maskMove98), (EN.Certificate.SharedKeys.v06531, maskMove99), (EN.Certificate.SharedKeys.v08414, maskMove85), (EN.Certificate.SharedKeys.v08998, maskMove87), (EN.Certificate.SharedKeys.v06152, maskMove100), (EN.Certificate.SharedKeys.v06573, maskMove101), (EN.Certificate.SharedKeys.v08778, maskMove89), (EN.Certificate.SharedKeys.v09017, maskMove91), (EN.Certificate.SharedKeys.v09694, maskMove102), (EN.Certificate.SharedKeys.v10265, maskMove103), (EN.Certificate.SharedKeys.v10680, maskMove93), (EN.Certificate.SharedKeys.v10913, maskMove95)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2236523) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01230, maskMove79), (EN.Certificate.SharedKeys.v04040, maskMove104), (EN.Certificate.SharedKeys.v04305, maskMove97), (EN.Certificate.SharedKeys.v05350, maskMove82), (EN.Certificate.SharedKeys.v05938, maskMove83), (EN.Certificate.SharedKeys.v06120, maskMove105), (EN.Certificate.SharedKeys.v06531, maskMove99), (EN.Certificate.SharedKeys.v08743, maskMove86), (EN.Certificate.SharedKeys.v08998, maskMove87), (EN.Certificate.SharedKeys.v05632, maskMove106), (EN.Certificate.SharedKeys.v06573, maskMove101), (EN.Certificate.SharedKeys.v08427, maskMove90), (EN.Certificate.SharedKeys.v09017, maskMove91), (EN.Certificate.SharedKeys.v09686, maskMove107), (EN.Certificate.SharedKeys.v10265, maskMove103), (EN.Certificate.SharedKeys.v10694, maskMove94), (EN.Certificate.SharedKeys.v10913, maskMove95)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-7258191) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01225, maskMove79), (EN.Certificate.SharedKeys.v05125, maskMove108), (EN.Certificate.SharedKeys.v05597, maskMove98), (EN.Certificate.SharedKeys.v06120, maskMove105), (EN.Certificate.SharedKeys.v06531, maskMove99), (EN.Certificate.SharedKeys.v08265, maskMove84), (EN.Certificate.SharedKeys.v08414, maskMove85), (EN.Certificate.SharedKeys.v08743, maskMove86), (EN.Certificate.SharedKeys.v08998, maskMove87), (EN.Certificate.SharedKeys.v09554, maskMove109), (EN.Certificate.SharedKeys.v09694, maskMove102), (EN.Certificate.SharedKeys.v09686, maskMove107), (EN.Certificate.SharedKeys.v10265, maskMove103), (EN.Certificate.SharedKeys.v10395, maskMove92), (EN.Certificate.SharedKeys.v10680, maskMove93), (EN.Certificate.SharedKeys.v10694, maskMove94), (EN.Certificate.SharedKeys.v10913, maskMove95)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-13325469) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01224, maskMove79), (EN.Certificate.SharedKeys.v05167, maskMove110), (EN.Certificate.SharedKeys.v06152, maskMove100), (EN.Certificate.SharedKeys.v05632, maskMove106), (EN.Certificate.SharedKeys.v06573, maskMove101), (EN.Certificate.SharedKeys.v08282, maskMove88), (EN.Certificate.SharedKeys.v08778, maskMove89), (EN.Certificate.SharedKeys.v08427, maskMove90), (EN.Certificate.SharedKeys.v09017, maskMove91), (EN.Certificate.SharedKeys.v09554, maskMove109), (EN.Certificate.SharedKeys.v09694, maskMove102), (EN.Certificate.SharedKeys.v09686, maskMove107), (EN.Certificate.SharedKeys.v10265, maskMove103), (EN.Certificate.SharedKeys.v10395, maskMove92), (EN.Certificate.SharedKeys.v10680, maskMove93), (EN.Certificate.SharedKeys.v10694, maskMove94), (EN.Certificate.SharedKeys.v10913, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (115051) 67108864, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04925, maskMove111), (EN.Certificate.SharedKeys.v16235, maskMove112), (EN.Certificate.SharedKeys.v16879, maskMove2), (EN.Certificate.SharedKeys.v16885, maskMove34), (EN.Certificate.SharedKeys.v18379, maskMove4), (EN.Certificate.SharedKeys.v18089, maskMove50), (EN.Certificate.SharedKeys.v18845, maskMove6), (EN.Certificate.SharedKeys.v21865, maskMove36), (EN.Certificate.SharedKeys.v22504, maskMove8), (EN.Certificate.SharedKeys.v18095, maskMove58), (EN.Certificate.SharedKeys.v21871, maskMove10), (EN.Certificate.SharedKeys.v18851, maskMove38), (EN.Certificate.SharedKeys.v22510, maskMove12), (EN.Certificate.SharedKeys.v25654, maskMove52), (EN.Certificate.SharedKeys.v25801, maskMove14), (EN.Certificate.SharedKeys.v25808, maskMove40), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v21774, maskMove62), (EN.Certificate.SharedKeys.v21871, maskMove18), (EN.Certificate.SharedKeys.v21883, maskMove42), (EN.Certificate.SharedKeys.v22510, maskMove20), (EN.Certificate.SharedKeys.v25746, maskMove54), (EN.Certificate.SharedKeys.v25801, maskMove22), (EN.Certificate.SharedKeys.v26437, maskMove44), (EN.Certificate.SharedKeys.v26475, maskMove24), (EN.Certificate.SharedKeys.v25759, maskMove60), (EN.Certificate.SharedKeys.v26441, maskMove26), (EN.Certificate.SharedKeys.v25814, maskMove46), (EN.Certificate.SharedKeys.v26479, maskMove28), (EN.Certificate.SharedKeys.v27328, maskMove56), (EN.Certificate.SharedKeys.v27364, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove48), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨691, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (115051) 67108864, #[(⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04925, maskMove111), (EN.Certificate.SharedKeys.v16235, maskMove112), (EN.Certificate.SharedKeys.v16879, maskMove2), (EN.Certificate.SharedKeys.v16885, maskMove34), (EN.Certificate.SharedKeys.v18379, maskMove4), (EN.Certificate.SharedKeys.v18089, maskMove50), (EN.Certificate.SharedKeys.v18845, maskMove6), (EN.Certificate.SharedKeys.v21865, maskMove36), (EN.Certificate.SharedKeys.v22504, maskMove8), (EN.Certificate.SharedKeys.v18095, maskMove58), (EN.Certificate.SharedKeys.v21871, maskMove10), (EN.Certificate.SharedKeys.v18851, maskMove38), (EN.Certificate.SharedKeys.v22510, maskMove12), (EN.Certificate.SharedKeys.v25654, maskMove52), (EN.Certificate.SharedKeys.v25801, maskMove14), (EN.Certificate.SharedKeys.v25808, maskMove40), (EN.Certificate.SharedKeys.v26475, maskMove16), (EN.Certificate.SharedKeys.v21774, maskMove62), (EN.Certificate.SharedKeys.v21871, maskMove18), (EN.Certificate.SharedKeys.v21883, maskMove42), (EN.Certificate.SharedKeys.v22510, maskMove20), (EN.Certificate.SharedKeys.v25746, maskMove54), (EN.Certificate.SharedKeys.v25801, maskMove22), (EN.Certificate.SharedKeys.v26437, maskMove44), (EN.Certificate.SharedKeys.v26475, maskMove24), (EN.Certificate.SharedKeys.v25759, maskMove60), (EN.Certificate.SharedKeys.v26441, maskMove26), (EN.Certificate.SharedKeys.v25814, maskMove46), (EN.Certificate.SharedKeys.v26479, maskMove28), (EN.Certificate.SharedKeys.v27328, maskMove56), (EN.Certificate.SharedKeys.v27364, maskMove30), (EN.Certificate.SharedKeys.v27368, maskMove48), (EN.Certificate.SharedKeys.v27391, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00691.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04464
end
