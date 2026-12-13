module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4856527) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06285, maskMove0), (EN.Certificate.SharedKeys.v24693, maskMove1), (EN.Certificate.SharedKeys.v25174, maskMove2), (EN.Certificate.SharedKeys.v24913, maskMove3), (EN.Certificate.SharedKeys.v25387, maskMove4), (EN.Certificate.SharedKeys.v27499, maskMove5), (EN.Certificate.SharedKeys.v28342, maskMove6), (EN.Certificate.SharedKeys.v27843, maskMove7), (EN.Certificate.SharedKeys.v29031, maskMove8), (EN.Certificate.SharedKeys.v28453, maskMove9), (EN.Certificate.SharedKeys.v28563, maskMove10), (EN.Certificate.SharedKeys.v29105, maskMove11), (EN.Certificate.SharedKeys.v29237, maskMove12), (EN.Certificate.SharedKeys.v31389, maskMove13), (EN.Certificate.SharedKeys.v31435, maskMove14), (EN.Certificate.SharedKeys.v31746, maskMove15), (EN.Certificate.SharedKeys.v31800, maskMove16), (EN.Certificate.SharedKeys.v32129, maskMove17), (EN.Certificate.SharedKeys.v32180, maskMove18), (EN.Certificate.SharedKeys.v32604, maskMove19), (EN.Certificate.SharedKeys.v32670, maskMove20), (EN.Certificate.SharedKeys.v33101, maskMove21), (EN.Certificate.SharedKeys.v33143, maskMove22), (EN.Certificate.SharedKeys.v33210, maskMove23), (EN.Certificate.SharedKeys.v33288, maskMove24), (EN.Certificate.SharedKeys.v33321, maskMove25), (EN.Certificate.SharedKeys.v33359, maskMove26), (EN.Certificate.SharedKeys.v33423, maskMove27), (EN.Certificate.SharedKeys.v33501, maskMove28), (EN.Certificate.SharedKeys.v33567, maskMove29), (EN.Certificate.SharedKeys.v33645, maskMove30), (EN.Certificate.SharedKeys.v33723, maskMove31), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-6417855) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02756, maskMove33), (EN.Certificate.SharedKeys.v06297, maskMove34), (EN.Certificate.SharedKeys.v09683, maskMove35), (EN.Certificate.SharedKeys.v07859, maskMove36), (EN.Certificate.SharedKeys.v10702, maskMove37), (EN.Certificate.SharedKeys.v12543, maskMove38), (EN.Certificate.SharedKeys.v12950, maskMove39), (EN.Certificate.SharedKeys.v12995, maskMove40), (EN.Certificate.SharedKeys.v13797, maskMove41), (EN.Certificate.SharedKeys.v10332, maskMove42), (EN.Certificate.SharedKeys.v13584, maskMove43), (EN.Certificate.SharedKeys.v11241, maskMove44), (EN.Certificate.SharedKeys.v14023, maskMove45), (EN.Certificate.SharedKeys.v14668, maskMove46), (EN.Certificate.SharedKeys.v14813, maskMove47), (EN.Certificate.SharedKeys.v14878, maskMove48), (EN.Certificate.SharedKeys.v15116, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1209377) 33554432, #[(⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02763, maskMove33), (EN.Certificate.SharedKeys.v05676, maskMove50), (EN.Certificate.SharedKeys.v07703, maskMove51), (EN.Certificate.SharedKeys.v09728, maskMove52), (EN.Certificate.SharedKeys.v10616, maskMove53), (EN.Certificate.SharedKeys.v07859, maskMove36), (EN.Certificate.SharedKeys.v10702, maskMove37), (EN.Certificate.SharedKeys.v12995, maskMove40), (EN.Certificate.SharedKeys.v13797, maskMove41), (EN.Certificate.SharedKeys.v10006, maskMove54), (EN.Certificate.SharedKeys.v13083, maskMove55), (EN.Certificate.SharedKeys.v13539, maskMove56), (EN.Certificate.SharedKeys.v13915, maskMove57), (EN.Certificate.SharedKeys.v11241, maskMove44), (EN.Certificate.SharedKeys.v14023, maskMove45), (EN.Certificate.SharedKeys.v14878, maskMove48), (EN.Certificate.SharedKeys.v15116, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (947895) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02768, maskMove33), (EN.Certificate.SharedKeys.v05612, maskMove58), (EN.Certificate.SharedKeys.v07703, maskMove51), (EN.Certificate.SharedKeys.v07770, maskMove59), (EN.Certificate.SharedKeys.v10616, maskMove53), (EN.Certificate.SharedKeys.v09683, maskMove35), (EN.Certificate.SharedKeys.v10702, maskMove37), (EN.Certificate.SharedKeys.v12950, maskMove39), (EN.Certificate.SharedKeys.v13797, maskMove41), (EN.Certificate.SharedKeys.v09850, maskMove60), (EN.Certificate.SharedKeys.v13083, maskMove55), (EN.Certificate.SharedKeys.v11103, maskMove61), (EN.Certificate.SharedKeys.v13915, maskMove57), (EN.Certificate.SharedKeys.v13584, maskMove43), (EN.Certificate.SharedKeys.v14023, maskMove45), (EN.Certificate.SharedKeys.v14813, maskMove47), (EN.Certificate.SharedKeys.v15116, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1811655) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02755, maskMove33), (EN.Certificate.SharedKeys.v08269, maskMove62), (EN.Certificate.SharedKeys.v09850, maskMove60), (EN.Certificate.SharedKeys.v10006, maskMove54), (EN.Certificate.SharedKeys.v13083, maskMove55), (EN.Certificate.SharedKeys.v10321, maskMove63), (EN.Certificate.SharedKeys.v11103, maskMove61), (EN.Certificate.SharedKeys.v13539, maskMove56), (EN.Certificate.SharedKeys.v13915, maskMove57), (EN.Certificate.SharedKeys.v10332, maskMove42), (EN.Certificate.SharedKeys.v13584, maskMove43), (EN.Certificate.SharedKeys.v11241, maskMove44), (EN.Certificate.SharedKeys.v14023, maskMove45), (EN.Certificate.SharedKeys.v14668, maskMove46), (EN.Certificate.SharedKeys.v14813, maskMove47), (EN.Certificate.SharedKeys.v14878, maskMove48), (EN.Certificate.SharedKeys.v15116, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2411649) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02759, maskMove33), (EN.Certificate.SharedKeys.v06279, maskMove64), (EN.Certificate.SharedKeys.v07770, maskMove59), (EN.Certificate.SharedKeys.v09728, maskMove52), (EN.Certificate.SharedKeys.v10616, maskMove53), (EN.Certificate.SharedKeys.v12543, maskMove38), (EN.Certificate.SharedKeys.v12950, maskMove39), (EN.Certificate.SharedKeys.v12995, maskMove40), (EN.Certificate.SharedKeys.v13797, maskMove41), (EN.Certificate.SharedKeys.v10321, maskMove63), (EN.Certificate.SharedKeys.v11103, maskMove61), (EN.Certificate.SharedKeys.v13539, maskMove56), (EN.Certificate.SharedKeys.v13915, maskMove57), (EN.Certificate.SharedKeys.v14668, maskMove46), (EN.Certificate.SharedKeys.v14813, maskMove47), (EN.Certificate.SharedKeys.v14878, maskMove48), (EN.Certificate.SharedKeys.v15116, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3368767) 67108864, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06297, maskMove0), (EN.Certificate.SharedKeys.v16562, maskMove65), (EN.Certificate.SharedKeys.v17335, maskMove66), (EN.Certificate.SharedKeys.v18646, maskMove67), (EN.Certificate.SharedKeys.v19631, maskMove68), (EN.Certificate.SharedKeys.v18719, maskMove69), (EN.Certificate.SharedKeys.v19741, maskMove70), (EN.Certificate.SharedKeys.v22979, maskMove71), (EN.Certificate.SharedKeys.v23345, maskMove72), (EN.Certificate.SharedKeys.v22189, maskMove73), (EN.Certificate.SharedKeys.v24340, maskMove74), (EN.Certificate.SharedKeys.v25880, maskMove75), (EN.Certificate.SharedKeys.v26867, maskMove76), (EN.Certificate.SharedKeys.v26288, maskMove77), (EN.Certificate.SharedKeys.v27081, maskMove78), (EN.Certificate.SharedKeys.v30548, maskMove79), (EN.Certificate.SharedKeys.v31049, maskMove80), (EN.Certificate.SharedKeys.v25176, maskMove2), (EN.Certificate.SharedKeys.v25389, maskMove4), (EN.Certificate.SharedKeys.v28345, maskMove6), (EN.Certificate.SharedKeys.v29034, maskMove8), (EN.Certificate.SharedKeys.v28566, maskMove10), (EN.Certificate.SharedKeys.v29240, maskMove12), (EN.Certificate.SharedKeys.v31436, maskMove14), (EN.Certificate.SharedKeys.v31801, maskMove16), (EN.Certificate.SharedKeys.v32181, maskMove18), (EN.Certificate.SharedKeys.v32671, maskMove20), (EN.Certificate.SharedKeys.v33144, maskMove22), (EN.Certificate.SharedKeys.v33289, maskMove24), (EN.Certificate.SharedKeys.v33360, maskMove26), (EN.Certificate.SharedKeys.v33502, maskMove28), (EN.Certificate.SharedKeys.v33646, maskMove30), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (6226027) 67108864, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06296, maskMove0), (EN.Certificate.SharedKeys.v16965, maskMove81), (EN.Certificate.SharedKeys.v17335, maskMove66), (EN.Certificate.SharedKeys.v19447, maskMove82), (EN.Certificate.SharedKeys.v19631, maskMove68), (EN.Certificate.SharedKeys.v19520, maskMove83), (EN.Certificate.SharedKeys.v19741, maskMove70), (EN.Certificate.SharedKeys.v23254, maskMove84), (EN.Certificate.SharedKeys.v23345, maskMove72), (EN.Certificate.SharedKeys.v24220, maskMove85), (EN.Certificate.SharedKeys.v24340, maskMove74), (EN.Certificate.SharedKeys.v26614, maskMove86), (EN.Certificate.SharedKeys.v26867, maskMove76), (EN.Certificate.SharedKeys.v26991, maskMove87), (EN.Certificate.SharedKeys.v27081, maskMove78), (EN.Certificate.SharedKeys.v30989, maskMove88), (EN.Certificate.SharedKeys.v31049, maskMove80), (EN.Certificate.SharedKeys.v24926, maskMove3), (EN.Certificate.SharedKeys.v25389, maskMove4), (EN.Certificate.SharedKeys.v27860, maskMove7), (EN.Certificate.SharedKeys.v29034, maskMove8), (EN.Certificate.SharedKeys.v29108, maskMove11), (EN.Certificate.SharedKeys.v29240, maskMove12), (EN.Certificate.SharedKeys.v31747, maskMove15), (EN.Certificate.SharedKeys.v31801, maskMove16), (EN.Certificate.SharedKeys.v32605, maskMove19), (EN.Certificate.SharedKeys.v32671, maskMove20), (EN.Certificate.SharedKeys.v33211, maskMove23), (EN.Certificate.SharedKeys.v33289, maskMove24), (EN.Certificate.SharedKeys.v33424, maskMove27), (EN.Certificate.SharedKeys.v33502, maskMove28), (EN.Certificate.SharedKeys.v33724, maskMove31), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2212633) 67108864, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06295, maskMove0), (EN.Certificate.SharedKeys.v18036, maskMove89), (EN.Certificate.SharedKeys.v18646, maskMove67), (EN.Certificate.SharedKeys.v19447, maskMove82), (EN.Certificate.SharedKeys.v19631, maskMove68), (EN.Certificate.SharedKeys.v22723, maskMove90), (EN.Certificate.SharedKeys.v22979, maskMove71), (EN.Certificate.SharedKeys.v23254, maskMove84), (EN.Certificate.SharedKeys.v23345, maskMove72), (EN.Certificate.SharedKeys.v24775, maskMove91), (EN.Certificate.SharedKeys.v25880, maskMove75), (EN.Certificate.SharedKeys.v26614, maskMove86), (EN.Certificate.SharedKeys.v26867, maskMove76), (EN.Certificate.SharedKeys.v30497, maskMove92), (EN.Certificate.SharedKeys.v30548, maskMove79), (EN.Certificate.SharedKeys.v30989, maskMove88), (EN.Certificate.SharedKeys.v31049, maskMove80), (EN.Certificate.SharedKeys.v27494, maskMove5), (EN.Certificate.SharedKeys.v28345, maskMove6), (EN.Certificate.SharedKeys.v27860, maskMove7), (EN.Certificate.SharedKeys.v29034, maskMove8), (EN.Certificate.SharedKeys.v31390, maskMove13), (EN.Certificate.SharedKeys.v31436, maskMove14), (EN.Certificate.SharedKeys.v31747, maskMove15), (EN.Certificate.SharedKeys.v31801, maskMove16), (EN.Certificate.SharedKeys.v33102, maskMove21), (EN.Certificate.SharedKeys.v33144, maskMove22), (EN.Certificate.SharedKeys.v33211, maskMove23), (EN.Certificate.SharedKeys.v33289, maskMove24), (EN.Certificate.SharedKeys.v33568, maskMove29), (EN.Certificate.SharedKeys.v33646, maskMove30), (EN.Certificate.SharedKeys.v33724, maskMove31), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-402309) 67108864, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06294, maskMove0), (EN.Certificate.SharedKeys.v18442, maskMove93), (EN.Certificate.SharedKeys.v18719, maskMove69), (EN.Certificate.SharedKeys.v19520, maskMove83), (EN.Certificate.SharedKeys.v19741, maskMove70), (EN.Certificate.SharedKeys.v22723, maskMove90), (EN.Certificate.SharedKeys.v22979, maskMove71), (EN.Certificate.SharedKeys.v23254, maskMove84), (EN.Certificate.SharedKeys.v23345, maskMove72), (EN.Certificate.SharedKeys.v26066, maskMove94), (EN.Certificate.SharedKeys.v26288, maskMove77), (EN.Certificate.SharedKeys.v26991, maskMove87), (EN.Certificate.SharedKeys.v27081, maskMove78), (EN.Certificate.SharedKeys.v30497, maskMove92), (EN.Certificate.SharedKeys.v30548, maskMove79), (EN.Certificate.SharedKeys.v30989, maskMove88), (EN.Certificate.SharedKeys.v31049, maskMove80), (EN.Certificate.SharedKeys.v28456, maskMove9), (EN.Certificate.SharedKeys.v28566, maskMove10), (EN.Certificate.SharedKeys.v29108, maskMove11), (EN.Certificate.SharedKeys.v29240, maskMove12), (EN.Certificate.SharedKeys.v31390, maskMove13), (EN.Certificate.SharedKeys.v31436, maskMove14), (EN.Certificate.SharedKeys.v31747, maskMove15), (EN.Certificate.SharedKeys.v31801, maskMove16), (EN.Certificate.SharedKeys.v33322, maskMove25), (EN.Certificate.SharedKeys.v33360, maskMove26), (EN.Certificate.SharedKeys.v33424, maskMove27), (EN.Certificate.SharedKeys.v33502, maskMove28), (EN.Certificate.SharedKeys.v33568, maskMove29), (EN.Certificate.SharedKeys.v33646, maskMove30), (EN.Certificate.SharedKeys.v33724, maskMove31), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5906519) 67108864, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06293, maskMove0), (EN.Certificate.SharedKeys.v21805, maskMove95), (EN.Certificate.SharedKeys.v22189, maskMove73), (EN.Certificate.SharedKeys.v24220, maskMove85), (EN.Certificate.SharedKeys.v24340, maskMove74), (EN.Certificate.SharedKeys.v24775, maskMove91), (EN.Certificate.SharedKeys.v25880, maskMove75), (EN.Certificate.SharedKeys.v26614, maskMove86), (EN.Certificate.SharedKeys.v26867, maskMove76), (EN.Certificate.SharedKeys.v26066, maskMove94), (EN.Certificate.SharedKeys.v26288, maskMove77), (EN.Certificate.SharedKeys.v26991, maskMove87), (EN.Certificate.SharedKeys.v27081, maskMove78), (EN.Certificate.SharedKeys.v30497, maskMove92), (EN.Certificate.SharedKeys.v30548, maskMove79), (EN.Certificate.SharedKeys.v30989, maskMove88), (EN.Certificate.SharedKeys.v31049, maskMove80), (EN.Certificate.SharedKeys.v32141, maskMove17), (EN.Certificate.SharedKeys.v32181, maskMove18), (EN.Certificate.SharedKeys.v32605, maskMove19), (EN.Certificate.SharedKeys.v32671, maskMove20), (EN.Certificate.SharedKeys.v33102, maskMove21), (EN.Certificate.SharedKeys.v33144, maskMove22), (EN.Certificate.SharedKeys.v33211, maskMove23), (EN.Certificate.SharedKeys.v33289, maskMove24), (EN.Certificate.SharedKeys.v33322, maskMove25), (EN.Certificate.SharedKeys.v33360, maskMove26), (EN.Certificate.SharedKeys.v33424, maskMove27), (EN.Certificate.SharedKeys.v33502, maskMove28), (EN.Certificate.SharedKeys.v33568, maskMove29), (EN.Certificate.SharedKeys.v33646, maskMove30), (EN.Certificate.SharedKeys.v33724, maskMove31), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5783765) 33554432, #[(⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06292, maskMove0), (EN.Certificate.SharedKeys.v24707, maskMove1), (EN.Certificate.SharedKeys.v25176, maskMove2), (EN.Certificate.SharedKeys.v24926, maskMove3), (EN.Certificate.SharedKeys.v25389, maskMove4), (EN.Certificate.SharedKeys.v27494, maskMove5), (EN.Certificate.SharedKeys.v28345, maskMove6), (EN.Certificate.SharedKeys.v27860, maskMove7), (EN.Certificate.SharedKeys.v29034, maskMove8), (EN.Certificate.SharedKeys.v28456, maskMove9), (EN.Certificate.SharedKeys.v28566, maskMove10), (EN.Certificate.SharedKeys.v29108, maskMove11), (EN.Certificate.SharedKeys.v29240, maskMove12), (EN.Certificate.SharedKeys.v31390, maskMove13), (EN.Certificate.SharedKeys.v31436, maskMove14), (EN.Certificate.SharedKeys.v31747, maskMove15), (EN.Certificate.SharedKeys.v31801, maskMove16), (EN.Certificate.SharedKeys.v32141, maskMove17), (EN.Certificate.SharedKeys.v32181, maskMove18), (EN.Certificate.SharedKeys.v32605, maskMove19), (EN.Certificate.SharedKeys.v32671, maskMove20), (EN.Certificate.SharedKeys.v33102, maskMove21), (EN.Certificate.SharedKeys.v33144, maskMove22), (EN.Certificate.SharedKeys.v33211, maskMove23), (EN.Certificate.SharedKeys.v33289, maskMove24), (EN.Certificate.SharedKeys.v33322, maskMove25), (EN.Certificate.SharedKeys.v33360, maskMove26), (EN.Certificate.SharedKeys.v33424, maskMove27), (EN.Certificate.SharedKeys.v33502, maskMove28), (EN.Certificate.SharedKeys.v33568, maskMove29), (EN.Certificate.SharedKeys.v33646, maskMove30), (EN.Certificate.SharedKeys.v33724, maskMove31), (EN.Certificate.SharedKeys.v33815, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2015649) 33554432, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06304, maskMove0), (EN.Certificate.SharedKeys.v16563, maskMove65), (EN.Certificate.SharedKeys.v17336, maskMove66), (EN.Certificate.SharedKeys.v18657, maskMove67), (EN.Certificate.SharedKeys.v19632, maskMove68), (EN.Certificate.SharedKeys.v18723, maskMove96), (EN.Certificate.SharedKeys.v19742, maskMove70), (EN.Certificate.SharedKeys.v22982, maskMove71), (EN.Certificate.SharedKeys.v23346, maskMove72), (EN.Certificate.SharedKeys.v22205, maskMove73), (EN.Certificate.SharedKeys.v24342, maskMove74), (EN.Certificate.SharedKeys.v25892, maskMove75), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v26298, maskMove97), (EN.Certificate.SharedKeys.v27082, maskMove78), (EN.Certificate.SharedKeys.v30549, maskMove79), (EN.Certificate.SharedKeys.v31050, maskMove80), (EN.Certificate.SharedKeys.v25155, maskMove2), (EN.Certificate.SharedKeys.v25380, maskMove4), (EN.Certificate.SharedKeys.v28331, maskMove6), (EN.Certificate.SharedKeys.v29023, maskMove8), (EN.Certificate.SharedKeys.v28552, maskMove10), (EN.Certificate.SharedKeys.v29224, maskMove12), (EN.Certificate.SharedKeys.v31437, maskMove14), (EN.Certificate.SharedKeys.v31802, maskMove16), (EN.Certificate.SharedKeys.v32182, maskMove18), (EN.Certificate.SharedKeys.v32672, maskMove20), (EN.Certificate.SharedKeys.v33145, maskMove22), (EN.Certificate.SharedKeys.v33290, maskMove24), (EN.Certificate.SharedKeys.v33361, maskMove26), (EN.Certificate.SharedKeys.v33503, maskMove28), (EN.Certificate.SharedKeys.v33647, maskMove30), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-332897) 33554432, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06303, maskMove0), (EN.Certificate.SharedKeys.v16966, maskMove81), (EN.Certificate.SharedKeys.v17336, maskMove66), (EN.Certificate.SharedKeys.v19448, maskMove82), (EN.Certificate.SharedKeys.v19632, maskMove68), (EN.Certificate.SharedKeys.v19522, maskMove83), (EN.Certificate.SharedKeys.v19742, maskMove70), (EN.Certificate.SharedKeys.v23256, maskMove84), (EN.Certificate.SharedKeys.v23346, maskMove72), (EN.Certificate.SharedKeys.v24221, maskMove98), (EN.Certificate.SharedKeys.v24342, maskMove74), (EN.Certificate.SharedKeys.v26616, maskMove86), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v26993, maskMove87), (EN.Certificate.SharedKeys.v27082, maskMove78), (EN.Certificate.SharedKeys.v30990, maskMove88), (EN.Certificate.SharedKeys.v31050, maskMove80), (EN.Certificate.SharedKeys.v24921, maskMove3), (EN.Certificate.SharedKeys.v25380, maskMove4), (EN.Certificate.SharedKeys.v27853, maskMove7), (EN.Certificate.SharedKeys.v29023, maskMove8), (EN.Certificate.SharedKeys.v29092, maskMove11), (EN.Certificate.SharedKeys.v29224, maskMove12), (EN.Certificate.SharedKeys.v31738, maskMove99), (EN.Certificate.SharedKeys.v31802, maskMove16), (EN.Certificate.SharedKeys.v32606, maskMove19), (EN.Certificate.SharedKeys.v32672, maskMove20), (EN.Certificate.SharedKeys.v33212, maskMove23), (EN.Certificate.SharedKeys.v33290, maskMove24), (EN.Certificate.SharedKeys.v33425, maskMove27), (EN.Certificate.SharedKeys.v33503, maskMove28), (EN.Certificate.SharedKeys.v33725, maskMove31), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2747821) 67108864, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06302, maskMove0), (EN.Certificate.SharedKeys.v18049, maskMove89), (EN.Certificate.SharedKeys.v18657, maskMove67), (EN.Certificate.SharedKeys.v19448, maskMove82), (EN.Certificate.SharedKeys.v19632, maskMove68), (EN.Certificate.SharedKeys.v22726, maskMove90), (EN.Certificate.SharedKeys.v22982, maskMove71), (EN.Certificate.SharedKeys.v23256, maskMove84), (EN.Certificate.SharedKeys.v23346, maskMove72), (EN.Certificate.SharedKeys.v24798, maskMove91), (EN.Certificate.SharedKeys.v25892, maskMove75), (EN.Certificate.SharedKeys.v26616, maskMove86), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v30498, maskMove92), (EN.Certificate.SharedKeys.v30549, maskMove79), (EN.Certificate.SharedKeys.v30990, maskMove88), (EN.Certificate.SharedKeys.v31050, maskMove80), (EN.Certificate.SharedKeys.v27504, maskMove5), (EN.Certificate.SharedKeys.v28331, maskMove6), (EN.Certificate.SharedKeys.v27853, maskMove7), (EN.Certificate.SharedKeys.v29023, maskMove8), (EN.Certificate.SharedKeys.v31382, maskMove100), (EN.Certificate.SharedKeys.v31437, maskMove14), (EN.Certificate.SharedKeys.v31738, maskMove99), (EN.Certificate.SharedKeys.v31802, maskMove16), (EN.Certificate.SharedKeys.v33103, maskMove21), (EN.Certificate.SharedKeys.v33145, maskMove22), (EN.Certificate.SharedKeys.v33212, maskMove23), (EN.Certificate.SharedKeys.v33290, maskMove24), (EN.Certificate.SharedKeys.v33569, maskMove29), (EN.Certificate.SharedKeys.v33647, maskMove30), (EN.Certificate.SharedKeys.v33725, maskMove31), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1820213) 33554432, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06301, maskMove0), (EN.Certificate.SharedKeys.v18446, maskMove93), (EN.Certificate.SharedKeys.v18723, maskMove96), (EN.Certificate.SharedKeys.v19522, maskMove83), (EN.Certificate.SharedKeys.v19742, maskMove70), (EN.Certificate.SharedKeys.v22726, maskMove90), (EN.Certificate.SharedKeys.v22982, maskMove71), (EN.Certificate.SharedKeys.v23256, maskMove84), (EN.Certificate.SharedKeys.v23346, maskMove72), (EN.Certificate.SharedKeys.v26078, maskMove94), (EN.Certificate.SharedKeys.v26298, maskMove97), (EN.Certificate.SharedKeys.v26993, maskMove87), (EN.Certificate.SharedKeys.v27082, maskMove78), (EN.Certificate.SharedKeys.v30498, maskMove92), (EN.Certificate.SharedKeys.v30549, maskMove79), (EN.Certificate.SharedKeys.v30990, maskMove88), (EN.Certificate.SharedKeys.v31050, maskMove80), (EN.Certificate.SharedKeys.v28442, maskMove9), (EN.Certificate.SharedKeys.v28552, maskMove10), (EN.Certificate.SharedKeys.v29092, maskMove11), (EN.Certificate.SharedKeys.v29224, maskMove12), (EN.Certificate.SharedKeys.v31382, maskMove100), (EN.Certificate.SharedKeys.v31437, maskMove14), (EN.Certificate.SharedKeys.v31738, maskMove99), (EN.Certificate.SharedKeys.v31802, maskMove16), (EN.Certificate.SharedKeys.v33323, maskMove25), (EN.Certificate.SharedKeys.v33361, maskMove26), (EN.Certificate.SharedKeys.v33425, maskMove27), (EN.Certificate.SharedKeys.v33503, maskMove28), (EN.Certificate.SharedKeys.v33569, maskMove29), (EN.Certificate.SharedKeys.v33647, maskMove30), (EN.Certificate.SharedKeys.v33725, maskMove31), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5777205) 67108864, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06300, maskMove0), (EN.Certificate.SharedKeys.v21813, maskMove1), (EN.Certificate.SharedKeys.v22205, maskMove2), (EN.Certificate.SharedKeys.v24221, maskMove3), (EN.Certificate.SharedKeys.v24342, maskMove4), (EN.Certificate.SharedKeys.v24798, maskMove5), (EN.Certificate.SharedKeys.v25892, maskMove6), (EN.Certificate.SharedKeys.v26616, maskMove7), (EN.Certificate.SharedKeys.v26869, maskMove8), (EN.Certificate.SharedKeys.v26078, maskMove9), (EN.Certificate.SharedKeys.v26298, maskMove10), (EN.Certificate.SharedKeys.v26993, maskMove11), (EN.Certificate.SharedKeys.v27082, maskMove12), (EN.Certificate.SharedKeys.v30498, maskMove13), (EN.Certificate.SharedKeys.v30549, maskMove14), (EN.Certificate.SharedKeys.v30990, maskMove15), (EN.Certificate.SharedKeys.v31050, maskMove16), (EN.Certificate.SharedKeys.v32142, maskMove17), (EN.Certificate.SharedKeys.v32182, maskMove18), (EN.Certificate.SharedKeys.v32606, maskMove19), (EN.Certificate.SharedKeys.v32672, maskMove20), (EN.Certificate.SharedKeys.v33103, maskMove21), (EN.Certificate.SharedKeys.v33145, maskMove22), (EN.Certificate.SharedKeys.v33212, maskMove23), (EN.Certificate.SharedKeys.v33290, maskMove24), (EN.Certificate.SharedKeys.v33323, maskMove25), (EN.Certificate.SharedKeys.v33361, maskMove26), (EN.Certificate.SharedKeys.v33425, maskMove27), (EN.Certificate.SharedKeys.v33503, maskMove28), (EN.Certificate.SharedKeys.v33569, maskMove29), (EN.Certificate.SharedKeys.v33647, maskMove30), (EN.Certificate.SharedKeys.v33725, maskMove31), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (305115) 67108864, #[(⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06299, maskMove0), (EN.Certificate.SharedKeys.v24696, maskMove33), (EN.Certificate.SharedKeys.v25155, maskMove34), (EN.Certificate.SharedKeys.v24921, maskMove35), (EN.Certificate.SharedKeys.v25380, maskMove36), (EN.Certificate.SharedKeys.v27504, maskMove37), (EN.Certificate.SharedKeys.v28331, maskMove38), (EN.Certificate.SharedKeys.v27853, maskMove39), (EN.Certificate.SharedKeys.v29023, maskMove40), (EN.Certificate.SharedKeys.v28442, maskMove41), (EN.Certificate.SharedKeys.v28552, maskMove42), (EN.Certificate.SharedKeys.v29092, maskMove43), (EN.Certificate.SharedKeys.v29224, maskMove44), (EN.Certificate.SharedKeys.v31382, maskMove45), (EN.Certificate.SharedKeys.v31437, maskMove46), (EN.Certificate.SharedKeys.v31738, maskMove47), (EN.Certificate.SharedKeys.v31802, maskMove48), (EN.Certificate.SharedKeys.v32142, maskMove17), (EN.Certificate.SharedKeys.v32182, maskMove18), (EN.Certificate.SharedKeys.v32606, maskMove19), (EN.Certificate.SharedKeys.v32672, maskMove20), (EN.Certificate.SharedKeys.v33103, maskMove21), (EN.Certificate.SharedKeys.v33145, maskMove22), (EN.Certificate.SharedKeys.v33212, maskMove23), (EN.Certificate.SharedKeys.v33290, maskMove24), (EN.Certificate.SharedKeys.v33323, maskMove25), (EN.Certificate.SharedKeys.v33361, maskMove26), (EN.Certificate.SharedKeys.v33425, maskMove27), (EN.Certificate.SharedKeys.v33503, maskMove28), (EN.Certificate.SharedKeys.v33569, maskMove29), (EN.Certificate.SharedKeys.v33647, maskMove30), (EN.Certificate.SharedKeys.v33725, maskMove31), (EN.Certificate.SharedKeys.v33816, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5336961) 67108864, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06311, maskMove0), (EN.Certificate.SharedKeys.v16565, maskMove49), (EN.Certificate.SharedKeys.v17337, maskMove50), (EN.Certificate.SharedKeys.v18658, maskMove51), (EN.Certificate.SharedKeys.v19633, maskMove52), (EN.Certificate.SharedKeys.v18725, maskMove53), (EN.Certificate.SharedKeys.v19744, maskMove54), (EN.Certificate.SharedKeys.v22983, maskMove55), (EN.Certificate.SharedKeys.v23347, maskMove56), (EN.Certificate.SharedKeys.v22208, maskMove2), (EN.Certificate.SharedKeys.v24343, maskMove4), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26870, maskMove8), (EN.Certificate.SharedKeys.v26301, maskMove10), (EN.Certificate.SharedKeys.v27085, maskMove12), (EN.Certificate.SharedKeys.v30553, maskMove14), (EN.Certificate.SharedKeys.v31055, maskMove16), (EN.Certificate.SharedKeys.v25159, maskMove34), (EN.Certificate.SharedKeys.v25368, maskMove57), (EN.Certificate.SharedKeys.v28333, maskMove38), (EN.Certificate.SharedKeys.v29009, maskMove58), (EN.Certificate.SharedKeys.v28555, maskMove42), (EN.Certificate.SharedKeys.v29228, maskMove44), (EN.Certificate.SharedKeys.v31441, maskMove46), (EN.Certificate.SharedKeys.v31807, maskMove48), (EN.Certificate.SharedKeys.v32185, maskMove18), (EN.Certificate.SharedKeys.v32676, maskMove20), (EN.Certificate.SharedKeys.v33147, maskMove22), (EN.Certificate.SharedKeys.v33291, maskMove24), (EN.Certificate.SharedKeys.v33364, maskMove26), (EN.Certificate.SharedKeys.v33504, maskMove28), (EN.Certificate.SharedKeys.v33648, maskMove30), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-187379) 67108864, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06310, maskMove0), (EN.Certificate.SharedKeys.v16939, maskMove59), (EN.Certificate.SharedKeys.v17337, maskMove50), (EN.Certificate.SharedKeys.v19449, maskMove60), (EN.Certificate.SharedKeys.v19633, maskMove52), (EN.Certificate.SharedKeys.v19524, maskMove61), (EN.Certificate.SharedKeys.v19744, maskMove54), (EN.Certificate.SharedKeys.v23257, maskMove62), (EN.Certificate.SharedKeys.v23347, maskMove56), (EN.Certificate.SharedKeys.v24222, maskMove3), (EN.Certificate.SharedKeys.v24343, maskMove4), (EN.Certificate.SharedKeys.v26617, maskMove7), (EN.Certificate.SharedKeys.v26870, maskMove8), (EN.Certificate.SharedKeys.v26995, maskMove63), (EN.Certificate.SharedKeys.v27085, maskMove12), (EN.Certificate.SharedKeys.v30992, maskMove15), (EN.Certificate.SharedKeys.v31055, maskMove16), (EN.Certificate.SharedKeys.v24891, maskMove35), (EN.Certificate.SharedKeys.v25368, maskMove57), (EN.Certificate.SharedKeys.v27818, maskMove39), (EN.Certificate.SharedKeys.v29009, maskMove58), (EN.Certificate.SharedKeys.v29096, maskMove43), (EN.Certificate.SharedKeys.v29228, maskMove44), (EN.Certificate.SharedKeys.v31741, maskMove47), (EN.Certificate.SharedKeys.v31807, maskMove48), (EN.Certificate.SharedKeys.v32610, maskMove19), (EN.Certificate.SharedKeys.v32676, maskMove20), (EN.Certificate.SharedKeys.v33213, maskMove23), (EN.Certificate.SharedKeys.v33291, maskMove24), (EN.Certificate.SharedKeys.v33426, maskMove27), (EN.Certificate.SharedKeys.v33504, maskMove28), (EN.Certificate.SharedKeys.v33726, maskMove31), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3941663) 67108864, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06309, maskMove0), (EN.Certificate.SharedKeys.v18031, maskMove64), (EN.Certificate.SharedKeys.v18658, maskMove51), (EN.Certificate.SharedKeys.v19449, maskMove60), (EN.Certificate.SharedKeys.v19633, maskMove52), (EN.Certificate.SharedKeys.v22727, maskMove65), (EN.Certificate.SharedKeys.v22983, maskMove55), (EN.Certificate.SharedKeys.v23257, maskMove62), (EN.Certificate.SharedKeys.v23347, maskMove56), (EN.Certificate.SharedKeys.v24771, maskMove5), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26617, maskMove7), (EN.Certificate.SharedKeys.v26870, maskMove8), (EN.Certificate.SharedKeys.v30499, maskMove13), (EN.Certificate.SharedKeys.v30553, maskMove14), (EN.Certificate.SharedKeys.v30992, maskMove15), (EN.Certificate.SharedKeys.v31055, maskMove16), (EN.Certificate.SharedKeys.v27471, maskMove37), (EN.Certificate.SharedKeys.v28333, maskMove38), (EN.Certificate.SharedKeys.v27818, maskMove39), (EN.Certificate.SharedKeys.v29009, maskMove58), (EN.Certificate.SharedKeys.v31384, maskMove45), (EN.Certificate.SharedKeys.v31441, maskMove46), (EN.Certificate.SharedKeys.v31741, maskMove47), (EN.Certificate.SharedKeys.v31807, maskMove48), (EN.Certificate.SharedKeys.v33105, maskMove21), (EN.Certificate.SharedKeys.v33147, maskMove22), (EN.Certificate.SharedKeys.v33213, maskMove23), (EN.Certificate.SharedKeys.v33291, maskMove24), (EN.Certificate.SharedKeys.v33570, maskMove29), (EN.Certificate.SharedKeys.v33648, maskMove30), (EN.Certificate.SharedKeys.v33726, maskMove31), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-974179) 33554432, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06308, maskMove0), (EN.Certificate.SharedKeys.v18450, maskMove66), (EN.Certificate.SharedKeys.v18725, maskMove53), (EN.Certificate.SharedKeys.v19524, maskMove61), (EN.Certificate.SharedKeys.v19744, maskMove54), (EN.Certificate.SharedKeys.v22727, maskMove65), (EN.Certificate.SharedKeys.v22983, maskMove55), (EN.Certificate.SharedKeys.v23257, maskMove62), (EN.Certificate.SharedKeys.v23347, maskMove56), (EN.Certificate.SharedKeys.v26083, maskMove9), (EN.Certificate.SharedKeys.v26301, maskMove10), (EN.Certificate.SharedKeys.v26995, maskMove63), (EN.Certificate.SharedKeys.v27085, maskMove12), (EN.Certificate.SharedKeys.v30499, maskMove13), (EN.Certificate.SharedKeys.v30553, maskMove14), (EN.Certificate.SharedKeys.v30992, maskMove15), (EN.Certificate.SharedKeys.v31055, maskMove16), (EN.Certificate.SharedKeys.v28445, maskMove41), (EN.Certificate.SharedKeys.v28555, maskMove42), (EN.Certificate.SharedKeys.v29096, maskMove43), (EN.Certificate.SharedKeys.v29228, maskMove44), (EN.Certificate.SharedKeys.v31384, maskMove45), (EN.Certificate.SharedKeys.v31441, maskMove46), (EN.Certificate.SharedKeys.v31741, maskMove47), (EN.Certificate.SharedKeys.v31807, maskMove48), (EN.Certificate.SharedKeys.v33326, maskMove25), (EN.Certificate.SharedKeys.v33364, maskMove26), (EN.Certificate.SharedKeys.v33426, maskMove27), (EN.Certificate.SharedKeys.v33504, maskMove28), (EN.Certificate.SharedKeys.v33570, maskMove29), (EN.Certificate.SharedKeys.v33648, maskMove30), (EN.Certificate.SharedKeys.v33726, maskMove31), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-198047) 4194304, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06307, maskMove0), (EN.Certificate.SharedKeys.v21815, maskMove1), (EN.Certificate.SharedKeys.v22208, maskMove2), (EN.Certificate.SharedKeys.v24222, maskMove3), (EN.Certificate.SharedKeys.v24343, maskMove4), (EN.Certificate.SharedKeys.v24771, maskMove5), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26617, maskMove7), (EN.Certificate.SharedKeys.v26870, maskMove8), (EN.Certificate.SharedKeys.v26083, maskMove9), (EN.Certificate.SharedKeys.v26301, maskMove10), (EN.Certificate.SharedKeys.v26995, maskMove63), (EN.Certificate.SharedKeys.v27085, maskMove12), (EN.Certificate.SharedKeys.v30499, maskMove13), (EN.Certificate.SharedKeys.v30553, maskMove14), (EN.Certificate.SharedKeys.v30992, maskMove15), (EN.Certificate.SharedKeys.v31055, maskMove16), (EN.Certificate.SharedKeys.v32145, maskMove17), (EN.Certificate.SharedKeys.v32185, maskMove18), (EN.Certificate.SharedKeys.v32610, maskMove19), (EN.Certificate.SharedKeys.v32676, maskMove20), (EN.Certificate.SharedKeys.v33105, maskMove21), (EN.Certificate.SharedKeys.v33147, maskMove22), (EN.Certificate.SharedKeys.v33213, maskMove23), (EN.Certificate.SharedKeys.v33291, maskMove24), (EN.Certificate.SharedKeys.v33326, maskMove25), (EN.Certificate.SharedKeys.v33364, maskMove26), (EN.Certificate.SharedKeys.v33426, maskMove27), (EN.Certificate.SharedKeys.v33504, maskMove28), (EN.Certificate.SharedKeys.v33570, maskMove29), (EN.Certificate.SharedKeys.v33648, maskMove30), (EN.Certificate.SharedKeys.v33726, maskMove31), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (43727) 8388608, #[(⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06306, maskMove0), (EN.Certificate.SharedKeys.v24678, maskMove33), (EN.Certificate.SharedKeys.v25159, maskMove34), (EN.Certificate.SharedKeys.v24891, maskMove35), (EN.Certificate.SharedKeys.v25368, maskMove57), (EN.Certificate.SharedKeys.v27471, maskMove37), (EN.Certificate.SharedKeys.v28333, maskMove38), (EN.Certificate.SharedKeys.v27818, maskMove39), (EN.Certificate.SharedKeys.v29009, maskMove58), (EN.Certificate.SharedKeys.v28445, maskMove41), (EN.Certificate.SharedKeys.v28555, maskMove42), (EN.Certificate.SharedKeys.v29096, maskMove43), (EN.Certificate.SharedKeys.v29228, maskMove44), (EN.Certificate.SharedKeys.v31384, maskMove45), (EN.Certificate.SharedKeys.v31441, maskMove46), (EN.Certificate.SharedKeys.v31741, maskMove47), (EN.Certificate.SharedKeys.v31807, maskMove48), (EN.Certificate.SharedKeys.v32145, maskMove17), (EN.Certificate.SharedKeys.v32185, maskMove18), (EN.Certificate.SharedKeys.v32610, maskMove19), (EN.Certificate.SharedKeys.v32676, maskMove20), (EN.Certificate.SharedKeys.v33105, maskMove21), (EN.Certificate.SharedKeys.v33147, maskMove22), (EN.Certificate.SharedKeys.v33213, maskMove23), (EN.Certificate.SharedKeys.v33291, maskMove24), (EN.Certificate.SharedKeys.v33326, maskMove25), (EN.Certificate.SharedKeys.v33364, maskMove26), (EN.Certificate.SharedKeys.v33426, maskMove27), (EN.Certificate.SharedKeys.v33504, maskMove28), (EN.Certificate.SharedKeys.v33570, maskMove29), (EN.Certificate.SharedKeys.v33648, maskMove30), (EN.Certificate.SharedKeys.v33726, maskMove31), (EN.Certificate.SharedKeys.v33817, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8374455) 67108864, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06318, maskMove0), (EN.Certificate.SharedKeys.v16566, maskMove49), (EN.Certificate.SharedKeys.v17338, maskMove50), (EN.Certificate.SharedKeys.v18661, maskMove51), (EN.Certificate.SharedKeys.v19635, maskMove52), (EN.Certificate.SharedKeys.v18724, maskMove53), (EN.Certificate.SharedKeys.v19743, maskMove54), (EN.Certificate.SharedKeys.v22984, maskMove55), (EN.Certificate.SharedKeys.v23348, maskMove56), (EN.Certificate.SharedKeys.v22209, maskMove2), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v25897, maskMove6), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26299, maskMove10), (EN.Certificate.SharedKeys.v27084, maskMove12), (EN.Certificate.SharedKeys.v30554, maskMove14), (EN.Certificate.SharedKeys.v31056, maskMove16), (EN.Certificate.SharedKeys.v25160, maskMove34), (EN.Certificate.SharedKeys.v25382, maskMove36), (EN.Certificate.SharedKeys.v28334, maskMove38), (EN.Certificate.SharedKeys.v29025, maskMove40), (EN.Certificate.SharedKeys.v28554, maskMove42), (EN.Certificate.SharedKeys.v29227, maskMove44), (EN.Certificate.SharedKeys.v31442, maskMove46), (EN.Certificate.SharedKeys.v31808, maskMove48), (EN.Certificate.SharedKeys.v32186, maskMove18), (EN.Certificate.SharedKeys.v32677, maskMove20), (EN.Certificate.SharedKeys.v33148, maskMove22), (EN.Certificate.SharedKeys.v33292, maskMove24), (EN.Certificate.SharedKeys.v33363, maskMove26), (EN.Certificate.SharedKeys.v33505, maskMove28), (EN.Certificate.SharedKeys.v33649, maskMove30), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-205197) 2097152, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06317, maskMove0), (EN.Certificate.SharedKeys.v16946, maskMove59), (EN.Certificate.SharedKeys.v17338, maskMove50), (EN.Certificate.SharedKeys.v19450, maskMove60), (EN.Certificate.SharedKeys.v19635, maskMove52), (EN.Certificate.SharedKeys.v19523, maskMove61), (EN.Certificate.SharedKeys.v19743, maskMove54), (EN.Certificate.SharedKeys.v23258, maskMove62), (EN.Certificate.SharedKeys.v23348, maskMove56), (EN.Certificate.SharedKeys.v24223, maskMove67), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v26620, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26994, maskMove11), (EN.Certificate.SharedKeys.v27084, maskMove12), (EN.Certificate.SharedKeys.v30993, maskMove15), (EN.Certificate.SharedKeys.v31056, maskMove16), (EN.Certificate.SharedKeys.v24906, maskMove35), (EN.Certificate.SharedKeys.v25382, maskMove36), (EN.Certificate.SharedKeys.v27835, maskMove39), (EN.Certificate.SharedKeys.v29025, maskMove40), (EN.Certificate.SharedKeys.v29095, maskMove43), (EN.Certificate.SharedKeys.v29227, maskMove44), (EN.Certificate.SharedKeys.v31742, maskMove47), (EN.Certificate.SharedKeys.v31808, maskMove48), (EN.Certificate.SharedKeys.v32611, maskMove19), (EN.Certificate.SharedKeys.v32677, maskMove20), (EN.Certificate.SharedKeys.v33214, maskMove23), (EN.Certificate.SharedKeys.v33292, maskMove24), (EN.Certificate.SharedKeys.v33427, maskMove27), (EN.Certificate.SharedKeys.v33505, maskMove28), (EN.Certificate.SharedKeys.v33727, maskMove31), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3897369) 33554432, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06316, maskMove0), (EN.Certificate.SharedKeys.v18051, maskMove64), (EN.Certificate.SharedKeys.v18661, maskMove51), (EN.Certificate.SharedKeys.v19450, maskMove60), (EN.Certificate.SharedKeys.v19635, maskMove52), (EN.Certificate.SharedKeys.v22728, maskMove65), (EN.Certificate.SharedKeys.v22984, maskMove55), (EN.Certificate.SharedKeys.v23258, maskMove62), (EN.Certificate.SharedKeys.v23348, maskMove56), (EN.Certificate.SharedKeys.v24799, maskMove5), (EN.Certificate.SharedKeys.v25897, maskMove6), (EN.Certificate.SharedKeys.v26620, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v30500, maskMove13), (EN.Certificate.SharedKeys.v30554, maskMove14), (EN.Certificate.SharedKeys.v30993, maskMove15), (EN.Certificate.SharedKeys.v31056, maskMove16), (EN.Certificate.SharedKeys.v27501, maskMove37), (EN.Certificate.SharedKeys.v28334, maskMove38), (EN.Certificate.SharedKeys.v27835, maskMove39), (EN.Certificate.SharedKeys.v29025, maskMove40), (EN.Certificate.SharedKeys.v31385, maskMove45), (EN.Certificate.SharedKeys.v31442, maskMove46), (EN.Certificate.SharedKeys.v31742, maskMove47), (EN.Certificate.SharedKeys.v31808, maskMove48), (EN.Certificate.SharedKeys.v33106, maskMove21), (EN.Certificate.SharedKeys.v33148, maskMove22), (EN.Certificate.SharedKeys.v33214, maskMove23), (EN.Certificate.SharedKeys.v33292, maskMove24), (EN.Certificate.SharedKeys.v33571, maskMove29), (EN.Certificate.SharedKeys.v33649, maskMove30), (EN.Certificate.SharedKeys.v33727, maskMove31), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4161589) 67108864, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06315, maskMove0), (EN.Certificate.SharedKeys.v18447, maskMove66), (EN.Certificate.SharedKeys.v18724, maskMove53), (EN.Certificate.SharedKeys.v19523, maskMove61), (EN.Certificate.SharedKeys.v19743, maskMove54), (EN.Certificate.SharedKeys.v22728, maskMove65), (EN.Certificate.SharedKeys.v22984, maskMove55), (EN.Certificate.SharedKeys.v23258, maskMove62), (EN.Certificate.SharedKeys.v23348, maskMove56), (EN.Certificate.SharedKeys.v26079, maskMove9), (EN.Certificate.SharedKeys.v26299, maskMove10), (EN.Certificate.SharedKeys.v26994, maskMove11), (EN.Certificate.SharedKeys.v27084, maskMove12), (EN.Certificate.SharedKeys.v30500, maskMove13), (EN.Certificate.SharedKeys.v30554, maskMove14), (EN.Certificate.SharedKeys.v30993, maskMove15), (EN.Certificate.SharedKeys.v31056, maskMove16), (EN.Certificate.SharedKeys.v28444, maskMove41), (EN.Certificate.SharedKeys.v28554, maskMove42), (EN.Certificate.SharedKeys.v29095, maskMove43), (EN.Certificate.SharedKeys.v29227, maskMove44), (EN.Certificate.SharedKeys.v31385, maskMove45), (EN.Certificate.SharedKeys.v31442, maskMove46), (EN.Certificate.SharedKeys.v31742, maskMove47), (EN.Certificate.SharedKeys.v31808, maskMove48), (EN.Certificate.SharedKeys.v33325, maskMove25), (EN.Certificate.SharedKeys.v33363, maskMove26), (EN.Certificate.SharedKeys.v33427, maskMove27), (EN.Certificate.SharedKeys.v33505, maskMove28), (EN.Certificate.SharedKeys.v33571, maskMove29), (EN.Certificate.SharedKeys.v33649, maskMove30), (EN.Certificate.SharedKeys.v33727, maskMove31), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-13841261) 67108864, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06314, maskMove0), (EN.Certificate.SharedKeys.v21816, maskMove1), (EN.Certificate.SharedKeys.v22209, maskMove2), (EN.Certificate.SharedKeys.v24223, maskMove67), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v24799, maskMove5), (EN.Certificate.SharedKeys.v25897, maskMove6), (EN.Certificate.SharedKeys.v26620, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26079, maskMove9), (EN.Certificate.SharedKeys.v26299, maskMove10), (EN.Certificate.SharedKeys.v26994, maskMove11), (EN.Certificate.SharedKeys.v27084, maskMove12), (EN.Certificate.SharedKeys.v30500, maskMove13), (EN.Certificate.SharedKeys.v30554, maskMove14), (EN.Certificate.SharedKeys.v30993, maskMove15), (EN.Certificate.SharedKeys.v31056, maskMove16), (EN.Certificate.SharedKeys.v32146, maskMove17), (EN.Certificate.SharedKeys.v32186, maskMove18), (EN.Certificate.SharedKeys.v32611, maskMove19), (EN.Certificate.SharedKeys.v32677, maskMove20), (EN.Certificate.SharedKeys.v33106, maskMove21), (EN.Certificate.SharedKeys.v33148, maskMove22), (EN.Certificate.SharedKeys.v33214, maskMove23), (EN.Certificate.SharedKeys.v33292, maskMove24), (EN.Certificate.SharedKeys.v33325, maskMove25), (EN.Certificate.SharedKeys.v33363, maskMove26), (EN.Certificate.SharedKeys.v33427, maskMove27), (EN.Certificate.SharedKeys.v33505, maskMove28), (EN.Certificate.SharedKeys.v33571, maskMove29), (EN.Certificate.SharedKeys.v33649, maskMove30), (EN.Certificate.SharedKeys.v33727, maskMove31), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4406017) 33554432, #[(⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06313, maskMove0), (EN.Certificate.SharedKeys.v24685, maskMove33), (EN.Certificate.SharedKeys.v25160, maskMove34), (EN.Certificate.SharedKeys.v24906, maskMove35), (EN.Certificate.SharedKeys.v25382, maskMove36), (EN.Certificate.SharedKeys.v27501, maskMove37), (EN.Certificate.SharedKeys.v28334, maskMove38), (EN.Certificate.SharedKeys.v27835, maskMove39), (EN.Certificate.SharedKeys.v29025, maskMove40), (EN.Certificate.SharedKeys.v28444, maskMove41), (EN.Certificate.SharedKeys.v28554, maskMove42), (EN.Certificate.SharedKeys.v29095, maskMove43), (EN.Certificate.SharedKeys.v29227, maskMove44), (EN.Certificate.SharedKeys.v31385, maskMove45), (EN.Certificate.SharedKeys.v31442, maskMove46), (EN.Certificate.SharedKeys.v31742, maskMove47), (EN.Certificate.SharedKeys.v31808, maskMove48), (EN.Certificate.SharedKeys.v32146, maskMove17), (EN.Certificate.SharedKeys.v32186, maskMove18), (EN.Certificate.SharedKeys.v32611, maskMove19), (EN.Certificate.SharedKeys.v32677, maskMove20), (EN.Certificate.SharedKeys.v33106, maskMove21), (EN.Certificate.SharedKeys.v33148, maskMove22), (EN.Certificate.SharedKeys.v33214, maskMove23), (EN.Certificate.SharedKeys.v33292, maskMove24), (EN.Certificate.SharedKeys.v33325, maskMove25), (EN.Certificate.SharedKeys.v33363, maskMove26), (EN.Certificate.SharedKeys.v33427, maskMove27), (EN.Certificate.SharedKeys.v33505, maskMove28), (EN.Certificate.SharedKeys.v33571, maskMove29), (EN.Certificate.SharedKeys.v33649, maskMove30), (EN.Certificate.SharedKeys.v33727, maskMove31), (EN.Certificate.SharedKeys.v33818, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-29131) 8388608, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06325, maskMove0), (EN.Certificate.SharedKeys.v16567, maskMove49), (EN.Certificate.SharedKeys.v17339, maskMove50), (EN.Certificate.SharedKeys.v18662, maskMove51), (EN.Certificate.SharedKeys.v19636, maskMove52), (EN.Certificate.SharedKeys.v18726, maskMove53), (EN.Certificate.SharedKeys.v19745, maskMove54), (EN.Certificate.SharedKeys.v22985, maskMove55), (EN.Certificate.SharedKeys.v23349, maskMove56), (EN.Certificate.SharedKeys.v22206, maskMove2), (EN.Certificate.SharedKeys.v24344, maskMove4), (EN.Certificate.SharedKeys.v25896, maskMove6), (EN.Certificate.SharedKeys.v26872, maskMove8), (EN.Certificate.SharedKeys.v26300, maskMove10), (EN.Certificate.SharedKeys.v27086, maskMove12), (EN.Certificate.SharedKeys.v30555, maskMove14), (EN.Certificate.SharedKeys.v31057, maskMove16), (EN.Certificate.SharedKeys.v25161, maskMove34), (EN.Certificate.SharedKeys.v25383, maskMove36), (EN.Certificate.SharedKeys.v28335, maskMove38), (EN.Certificate.SharedKeys.v29026, maskMove40), (EN.Certificate.SharedKeys.v28556, maskMove42), (EN.Certificate.SharedKeys.v29229, maskMove44), (EN.Certificate.SharedKeys.v31443, maskMove46), (EN.Certificate.SharedKeys.v31809, maskMove48), (EN.Certificate.SharedKeys.v32187, maskMove18), (EN.Certificate.SharedKeys.v32678, maskMove20), (EN.Certificate.SharedKeys.v33149, maskMove22), (EN.Certificate.SharedKeys.v33293, maskMove24), (EN.Certificate.SharedKeys.v33365, maskMove26), (EN.Certificate.SharedKeys.v33506, maskMove28), (EN.Certificate.SharedKeys.v33650, maskMove30), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2775687) 67108864, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06324, maskMove0), (EN.Certificate.SharedKeys.v16952, maskMove59), (EN.Certificate.SharedKeys.v17339, maskMove50), (EN.Certificate.SharedKeys.v19451, maskMove60), (EN.Certificate.SharedKeys.v19636, maskMove52), (EN.Certificate.SharedKeys.v19526, maskMove61), (EN.Certificate.SharedKeys.v19745, maskMove54), (EN.Certificate.SharedKeys.v23259, maskMove62), (EN.Certificate.SharedKeys.v23349, maskMove56), (EN.Certificate.SharedKeys.v24222, maskMove67), (EN.Certificate.SharedKeys.v24344, maskMove4), (EN.Certificate.SharedKeys.v26619, maskMove7), (EN.Certificate.SharedKeys.v26872, maskMove8), (EN.Certificate.SharedKeys.v26995, maskMove11), (EN.Certificate.SharedKeys.v27086, maskMove12), (EN.Certificate.SharedKeys.v30994, maskMove15), (EN.Certificate.SharedKeys.v31057, maskMove16), (EN.Certificate.SharedKeys.v24912, maskMove35), (EN.Certificate.SharedKeys.v25383, maskMove36), (EN.Certificate.SharedKeys.v27842, maskMove39), (EN.Certificate.SharedKeys.v29026, maskMove40), (EN.Certificate.SharedKeys.v29097, maskMove43), (EN.Certificate.SharedKeys.v29229, maskMove44), (EN.Certificate.SharedKeys.v31743, maskMove47), (EN.Certificate.SharedKeys.v31809, maskMove48), (EN.Certificate.SharedKeys.v32612, maskMove19), (EN.Certificate.SharedKeys.v32678, maskMove20), (EN.Certificate.SharedKeys.v33215, maskMove23), (EN.Certificate.SharedKeys.v33293, maskMove24), (EN.Certificate.SharedKeys.v33428, maskMove27), (EN.Certificate.SharedKeys.v33506, maskMove28), (EN.Certificate.SharedKeys.v33728, maskMove31), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3383135) 67108864, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06323, maskMove0), (EN.Certificate.SharedKeys.v18050, maskMove1), (EN.Certificate.SharedKeys.v18662, maskMove2), (EN.Certificate.SharedKeys.v19451, maskMove3), (EN.Certificate.SharedKeys.v19636, maskMove4), (EN.Certificate.SharedKeys.v22729, maskMove5), (EN.Certificate.SharedKeys.v22985, maskMove6), (EN.Certificate.SharedKeys.v23259, maskMove7), (EN.Certificate.SharedKeys.v23349, maskMove8), (EN.Certificate.SharedKeys.v24793, maskMove9), (EN.Certificate.SharedKeys.v25896, maskMove10), (EN.Certificate.SharedKeys.v26619, maskMove11), (EN.Certificate.SharedKeys.v26872, maskMove12), (EN.Certificate.SharedKeys.v30501, maskMove13), (EN.Certificate.SharedKeys.v30555, maskMove14), (EN.Certificate.SharedKeys.v30994, maskMove15), (EN.Certificate.SharedKeys.v31057, maskMove16), (EN.Certificate.SharedKeys.v27497, maskMove17), (EN.Certificate.SharedKeys.v28335, maskMove18), (EN.Certificate.SharedKeys.v27842, maskMove19), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v31386, maskMove21), (EN.Certificate.SharedKeys.v31443, maskMove22), (EN.Certificate.SharedKeys.v31743, maskMove23), (EN.Certificate.SharedKeys.v31809, maskMove24), (EN.Certificate.SharedKeys.v33107, maskMove25), (EN.Certificate.SharedKeys.v33149, maskMove26), (EN.Certificate.SharedKeys.v33215, maskMove27), (EN.Certificate.SharedKeys.v33293, maskMove28), (EN.Certificate.SharedKeys.v33572, maskMove29), (EN.Certificate.SharedKeys.v33650, maskMove30), (EN.Certificate.SharedKeys.v33728, maskMove31), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4340923) 67108864, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06322, maskMove0), (EN.Certificate.SharedKeys.v18451, maskMove33), (EN.Certificate.SharedKeys.v18726, maskMove34), (EN.Certificate.SharedKeys.v19526, maskMove35), (EN.Certificate.SharedKeys.v19745, maskMove36), (EN.Certificate.SharedKeys.v22729, maskMove5), (EN.Certificate.SharedKeys.v22985, maskMove6), (EN.Certificate.SharedKeys.v23259, maskMove7), (EN.Certificate.SharedKeys.v23349, maskMove8), (EN.Certificate.SharedKeys.v26082, maskMove37), (EN.Certificate.SharedKeys.v26300, maskMove38), (EN.Certificate.SharedKeys.v26995, maskMove39), (EN.Certificate.SharedKeys.v27086, maskMove40), (EN.Certificate.SharedKeys.v30501, maskMove13), (EN.Certificate.SharedKeys.v30555, maskMove14), (EN.Certificate.SharedKeys.v30994, maskMove15), (EN.Certificate.SharedKeys.v31057, maskMove16), (EN.Certificate.SharedKeys.v28446, maskMove41), (EN.Certificate.SharedKeys.v28556, maskMove42), (EN.Certificate.SharedKeys.v29097, maskMove43), (EN.Certificate.SharedKeys.v29229, maskMove44), (EN.Certificate.SharedKeys.v31386, maskMove21), (EN.Certificate.SharedKeys.v31443, maskMove22), (EN.Certificate.SharedKeys.v31743, maskMove23), (EN.Certificate.SharedKeys.v31809, maskMove24), (EN.Certificate.SharedKeys.v33327, maskMove45), (EN.Certificate.SharedKeys.v33365, maskMove46), (EN.Certificate.SharedKeys.v33428, maskMove47), (EN.Certificate.SharedKeys.v33506, maskMove48), (EN.Certificate.SharedKeys.v33572, maskMove29), (EN.Certificate.SharedKeys.v33650, maskMove30), (EN.Certificate.SharedKeys.v33728, maskMove31), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-824141) 67108864, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06321, maskMove0), (EN.Certificate.SharedKeys.v21809, maskMove49), (EN.Certificate.SharedKeys.v22206, maskMove50), (EN.Certificate.SharedKeys.v24222, maskMove51), (EN.Certificate.SharedKeys.v24344, maskMove52), (EN.Certificate.SharedKeys.v24793, maskMove9), (EN.Certificate.SharedKeys.v25896, maskMove10), (EN.Certificate.SharedKeys.v26619, maskMove11), (EN.Certificate.SharedKeys.v26872, maskMove12), (EN.Certificate.SharedKeys.v26082, maskMove37), (EN.Certificate.SharedKeys.v26300, maskMove38), (EN.Certificate.SharedKeys.v26995, maskMove39), (EN.Certificate.SharedKeys.v27086, maskMove40), (EN.Certificate.SharedKeys.v30501, maskMove13), (EN.Certificate.SharedKeys.v30555, maskMove14), (EN.Certificate.SharedKeys.v30994, maskMove15), (EN.Certificate.SharedKeys.v31057, maskMove16), (EN.Certificate.SharedKeys.v32131, maskMove53), (EN.Certificate.SharedKeys.v32187, maskMove54), (EN.Certificate.SharedKeys.v32612, maskMove55), (EN.Certificate.SharedKeys.v32678, maskMove56), (EN.Certificate.SharedKeys.v33107, maskMove25), (EN.Certificate.SharedKeys.v33149, maskMove26), (EN.Certificate.SharedKeys.v33215, maskMove27), (EN.Certificate.SharedKeys.v33293, maskMove28), (EN.Certificate.SharedKeys.v33327, maskMove45), (EN.Certificate.SharedKeys.v33365, maskMove46), (EN.Certificate.SharedKeys.v33428, maskMove47), (EN.Certificate.SharedKeys.v33506, maskMove48), (EN.Certificate.SharedKeys.v33572, maskMove29), (EN.Certificate.SharedKeys.v33650, maskMove30), (EN.Certificate.SharedKeys.v33728, maskMove31), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5510677) 33554432, #[(⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06320, maskMove0), (EN.Certificate.SharedKeys.v24691, maskMove57), (EN.Certificate.SharedKeys.v25161, maskMove58), (EN.Certificate.SharedKeys.v24912, maskMove59), (EN.Certificate.SharedKeys.v25383, maskMove60), (EN.Certificate.SharedKeys.v27497, maskMove17), (EN.Certificate.SharedKeys.v28335, maskMove18), (EN.Certificate.SharedKeys.v27842, maskMove19), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v28446, maskMove41), (EN.Certificate.SharedKeys.v28556, maskMove42), (EN.Certificate.SharedKeys.v29097, maskMove43), (EN.Certificate.SharedKeys.v29229, maskMove44), (EN.Certificate.SharedKeys.v31386, maskMove21), (EN.Certificate.SharedKeys.v31443, maskMove22), (EN.Certificate.SharedKeys.v31743, maskMove23), (EN.Certificate.SharedKeys.v31809, maskMove24), (EN.Certificate.SharedKeys.v32131, maskMove53), (EN.Certificate.SharedKeys.v32187, maskMove54), (EN.Certificate.SharedKeys.v32612, maskMove55), (EN.Certificate.SharedKeys.v32678, maskMove56), (EN.Certificate.SharedKeys.v33107, maskMove25), (EN.Certificate.SharedKeys.v33149, maskMove26), (EN.Certificate.SharedKeys.v33215, maskMove27), (EN.Certificate.SharedKeys.v33293, maskMove28), (EN.Certificate.SharedKeys.v33327, maskMove45), (EN.Certificate.SharedKeys.v33365, maskMove46), (EN.Certificate.SharedKeys.v33428, maskMove47), (EN.Certificate.SharedKeys.v33506, maskMove48), (EN.Certificate.SharedKeys.v33572, maskMove29), (EN.Certificate.SharedKeys.v33650, maskMove30), (EN.Certificate.SharedKeys.v33728, maskMove31), (EN.Certificate.SharedKeys.v33819, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2647123) 67108864, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06332, maskMove0), (EN.Certificate.SharedKeys.v16568, maskMove61), (EN.Certificate.SharedKeys.v17340, maskMove62), (EN.Certificate.SharedKeys.v18659, maskMove2), (EN.Certificate.SharedKeys.v19638, maskMove4), (EN.Certificate.SharedKeys.v18725, maskMove63), (EN.Certificate.SharedKeys.v19746, maskMove36), (EN.Certificate.SharedKeys.v22986, maskMove6), (EN.Certificate.SharedKeys.v23351, maskMove8), (EN.Certificate.SharedKeys.v22210, maskMove50), (EN.Certificate.SharedKeys.v24346, maskMove52), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26875, maskMove12), (EN.Certificate.SharedKeys.v26301, maskMove64), (EN.Certificate.SharedKeys.v27089, maskMove40), (EN.Certificate.SharedKeys.v30556, maskMove14), (EN.Certificate.SharedKeys.v31058, maskMove16), (EN.Certificate.SharedKeys.v25163, maskMove58), (EN.Certificate.SharedKeys.v25385, maskMove60), (EN.Certificate.SharedKeys.v28338, maskMove18), (EN.Certificate.SharedKeys.v29029, maskMove20), (EN.Certificate.SharedKeys.v28559, maskMove42), (EN.Certificate.SharedKeys.v29232, maskMove44), (EN.Certificate.SharedKeys.v31444, maskMove22), (EN.Certificate.SharedKeys.v31810, maskMove24), (EN.Certificate.SharedKeys.v32188, maskMove54), (EN.Certificate.SharedKeys.v32679, maskMove56), (EN.Certificate.SharedKeys.v33150, maskMove26), (EN.Certificate.SharedKeys.v33294, maskMove28), (EN.Certificate.SharedKeys.v33366, maskMove46), (EN.Certificate.SharedKeys.v33507, maskMove48), (EN.Certificate.SharedKeys.v33651, maskMove30), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2490515) 67108864, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06331, maskMove0), (EN.Certificate.SharedKeys.v16967, maskMove65), (EN.Certificate.SharedKeys.v17340, maskMove62), (EN.Certificate.SharedKeys.v19452, maskMove3), (EN.Certificate.SharedKeys.v19638, maskMove4), (EN.Certificate.SharedKeys.v19527, maskMove35), (EN.Certificate.SharedKeys.v19746, maskMove36), (EN.Certificate.SharedKeys.v23260, maskMove7), (EN.Certificate.SharedKeys.v23351, maskMove8), (EN.Certificate.SharedKeys.v24224, maskMove66), (EN.Certificate.SharedKeys.v24346, maskMove52), (EN.Certificate.SharedKeys.v26622, maskMove11), (EN.Certificate.SharedKeys.v26875, maskMove12), (EN.Certificate.SharedKeys.v26997, maskMove39), (EN.Certificate.SharedKeys.v27089, maskMove40), (EN.Certificate.SharedKeys.v30995, maskMove15), (EN.Certificate.SharedKeys.v31058, maskMove16), (EN.Certificate.SharedKeys.v24923, maskMove59), (EN.Certificate.SharedKeys.v25385, maskMove60), (EN.Certificate.SharedKeys.v27856, maskMove19), (EN.Certificate.SharedKeys.v29029, maskMove20), (EN.Certificate.SharedKeys.v29100, maskMove43), (EN.Certificate.SharedKeys.v29232, maskMove44), (EN.Certificate.SharedKeys.v31747, maskMove23), (EN.Certificate.SharedKeys.v31810, maskMove24), (EN.Certificate.SharedKeys.v32613, maskMove55), (EN.Certificate.SharedKeys.v32679, maskMove56), (EN.Certificate.SharedKeys.v33216, maskMove27), (EN.Certificate.SharedKeys.v33294, maskMove28), (EN.Certificate.SharedKeys.v33429, maskMove47), (EN.Certificate.SharedKeys.v33507, maskMove48), (EN.Certificate.SharedKeys.v33729, maskMove31), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-304641) 67108864, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06330, maskMove0), (EN.Certificate.SharedKeys.v18037, maskMove1), (EN.Certificate.SharedKeys.v18659, maskMove2), (EN.Certificate.SharedKeys.v19452, maskMove3), (EN.Certificate.SharedKeys.v19638, maskMove4), (EN.Certificate.SharedKeys.v22730, maskMove5), (EN.Certificate.SharedKeys.v22986, maskMove6), (EN.Certificate.SharedKeys.v23260, maskMove7), (EN.Certificate.SharedKeys.v23351, maskMove8), (EN.Certificate.SharedKeys.v24778, maskMove9), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26622, maskMove11), (EN.Certificate.SharedKeys.v26875, maskMove12), (EN.Certificate.SharedKeys.v30502, maskMove13), (EN.Certificate.SharedKeys.v30556, maskMove14), (EN.Certificate.SharedKeys.v30995, maskMove15), (EN.Certificate.SharedKeys.v31058, maskMove16), (EN.Certificate.SharedKeys.v27492, maskMove17), (EN.Certificate.SharedKeys.v28338, maskMove18), (EN.Certificate.SharedKeys.v27856, maskMove19), (EN.Certificate.SharedKeys.v29029, maskMove20), (EN.Certificate.SharedKeys.v31390, maskMove21), (EN.Certificate.SharedKeys.v31444, maskMove22), (EN.Certificate.SharedKeys.v31747, maskMove23), (EN.Certificate.SharedKeys.v31810, maskMove24), (EN.Certificate.SharedKeys.v33108, maskMove25), (EN.Certificate.SharedKeys.v33150, maskMove26), (EN.Certificate.SharedKeys.v33216, maskMove27), (EN.Certificate.SharedKeys.v33294, maskMove28), (EN.Certificate.SharedKeys.v33573, maskMove29), (EN.Certificate.SharedKeys.v33651, maskMove30), (EN.Certificate.SharedKeys.v33729, maskMove31), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-887119) 16777216, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06329, maskMove0), (EN.Certificate.SharedKeys.v18448, maskMove33), (EN.Certificate.SharedKeys.v18725, maskMove63), (EN.Certificate.SharedKeys.v19527, maskMove35), (EN.Certificate.SharedKeys.v19746, maskMove36), (EN.Certificate.SharedKeys.v22730, maskMove5), (EN.Certificate.SharedKeys.v22986, maskMove6), (EN.Certificate.SharedKeys.v23260, maskMove7), (EN.Certificate.SharedKeys.v23351, maskMove8), (EN.Certificate.SharedKeys.v26081, maskMove37), (EN.Certificate.SharedKeys.v26301, maskMove64), (EN.Certificate.SharedKeys.v26997, maskMove39), (EN.Certificate.SharedKeys.v27089, maskMove40), (EN.Certificate.SharedKeys.v30502, maskMove13), (EN.Certificate.SharedKeys.v30556, maskMove14), (EN.Certificate.SharedKeys.v30995, maskMove15), (EN.Certificate.SharedKeys.v31058, maskMove16), (EN.Certificate.SharedKeys.v28449, maskMove41), (EN.Certificate.SharedKeys.v28559, maskMove42), (EN.Certificate.SharedKeys.v29100, maskMove43), (EN.Certificate.SharedKeys.v29232, maskMove44), (EN.Certificate.SharedKeys.v31390, maskMove21), (EN.Certificate.SharedKeys.v31444, maskMove22), (EN.Certificate.SharedKeys.v31747, maskMove23), (EN.Certificate.SharedKeys.v31810, maskMove24), (EN.Certificate.SharedKeys.v33328, maskMove45), (EN.Certificate.SharedKeys.v33366, maskMove46), (EN.Certificate.SharedKeys.v33429, maskMove47), (EN.Certificate.SharedKeys.v33507, maskMove48), (EN.Certificate.SharedKeys.v33573, maskMove29), (EN.Certificate.SharedKeys.v33651, maskMove30), (EN.Certificate.SharedKeys.v33729, maskMove31), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2292363) 67108864, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06328, maskMove0), (EN.Certificate.SharedKeys.v21817, maskMove67), (EN.Certificate.SharedKeys.v22210, maskMove50), (EN.Certificate.SharedKeys.v24224, maskMove66), (EN.Certificate.SharedKeys.v24346, maskMove52), (EN.Certificate.SharedKeys.v24778, maskMove9), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26622, maskMove11), (EN.Certificate.SharedKeys.v26875, maskMove12), (EN.Certificate.SharedKeys.v26081, maskMove37), (EN.Certificate.SharedKeys.v26301, maskMove64), (EN.Certificate.SharedKeys.v26997, maskMove39), (EN.Certificate.SharedKeys.v27089, maskMove40), (EN.Certificate.SharedKeys.v30502, maskMove13), (EN.Certificate.SharedKeys.v30556, maskMove14), (EN.Certificate.SharedKeys.v30995, maskMove15), (EN.Certificate.SharedKeys.v31058, maskMove16), (EN.Certificate.SharedKeys.v32147, maskMove68), (EN.Certificate.SharedKeys.v32188, maskMove54), (EN.Certificate.SharedKeys.v32613, maskMove55), (EN.Certificate.SharedKeys.v32679, maskMove56), (EN.Certificate.SharedKeys.v33108, maskMove25), (EN.Certificate.SharedKeys.v33150, maskMove26), (EN.Certificate.SharedKeys.v33216, maskMove27), (EN.Certificate.SharedKeys.v33294, maskMove28), (EN.Certificate.SharedKeys.v33328, maskMove45), (EN.Certificate.SharedKeys.v33366, maskMove46), (EN.Certificate.SharedKeys.v33429, maskMove47), (EN.Certificate.SharedKeys.v33507, maskMove48), (EN.Certificate.SharedKeys.v33573, maskMove29), (EN.Certificate.SharedKeys.v33651, maskMove30), (EN.Certificate.SharedKeys.v33729, maskMove31), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5029321) 67108864, #[(⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06327, maskMove0), (EN.Certificate.SharedKeys.v24700, maskMove57), (EN.Certificate.SharedKeys.v25163, maskMove58), (EN.Certificate.SharedKeys.v24923, maskMove59), (EN.Certificate.SharedKeys.v25385, maskMove60), (EN.Certificate.SharedKeys.v27492, maskMove17), (EN.Certificate.SharedKeys.v28338, maskMove18), (EN.Certificate.SharedKeys.v27856, maskMove19), (EN.Certificate.SharedKeys.v29029, maskMove20), (EN.Certificate.SharedKeys.v28449, maskMove41), (EN.Certificate.SharedKeys.v28559, maskMove42), (EN.Certificate.SharedKeys.v29100, maskMove43), (EN.Certificate.SharedKeys.v29232, maskMove44), (EN.Certificate.SharedKeys.v31390, maskMove21), (EN.Certificate.SharedKeys.v31444, maskMove22), (EN.Certificate.SharedKeys.v31747, maskMove23), (EN.Certificate.SharedKeys.v31810, maskMove24), (EN.Certificate.SharedKeys.v32147, maskMove68), (EN.Certificate.SharedKeys.v32188, maskMove54), (EN.Certificate.SharedKeys.v32613, maskMove55), (EN.Certificate.SharedKeys.v32679, maskMove56), (EN.Certificate.SharedKeys.v33108, maskMove25), (EN.Certificate.SharedKeys.v33150, maskMove26), (EN.Certificate.SharedKeys.v33216, maskMove27), (EN.Certificate.SharedKeys.v33294, maskMove28), (EN.Certificate.SharedKeys.v33328, maskMove45), (EN.Certificate.SharedKeys.v33366, maskMove46), (EN.Certificate.SharedKeys.v33429, maskMove47), (EN.Certificate.SharedKeys.v33507, maskMove48), (EN.Certificate.SharedKeys.v33573, maskMove29), (EN.Certificate.SharedKeys.v33651, maskMove30), (EN.Certificate.SharedKeys.v33729, maskMove31), (EN.Certificate.SharedKeys.v33820, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-641303) 16777216, #[(⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02557, maskMove69), (EN.Certificate.SharedKeys.v06339, maskMove70), (EN.Certificate.SharedKeys.v09616, maskMove71), (EN.Certificate.SharedKeys.v07715, maskMove72), (EN.Certificate.SharedKeys.v10415, maskMove73), (EN.Certificate.SharedKeys.v12519, maskMove74), (EN.Certificate.SharedKeys.v12832, maskMove75), (EN.Certificate.SharedKeys.v12833, maskMove76), (EN.Certificate.SharedKeys.v13625, maskMove77), (EN.Certificate.SharedKeys.v10379, maskMove78), (EN.Certificate.SharedKeys.v13463, maskMove79), (EN.Certificate.SharedKeys.v11120, maskMove80), (EN.Certificate.SharedKeys.v13831, maskMove81), (EN.Certificate.SharedKeys.v14650, maskMove82), (EN.Certificate.SharedKeys.v14721, maskMove83), (EN.Certificate.SharedKeys.v14724, maskMove84), (EN.Certificate.SharedKeys.v15047, maskMove85)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1940101) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02561, maskMove69), (EN.Certificate.SharedKeys.v05494, maskMove86), (EN.Certificate.SharedKeys.v07629, maskMove87), (EN.Certificate.SharedKeys.v09615, maskMove88), (EN.Certificate.SharedKeys.v10413, maskMove89), (EN.Certificate.SharedKeys.v07715, maskMove72), (EN.Certificate.SharedKeys.v10415, maskMove73), (EN.Certificate.SharedKeys.v12833, maskMove76), (EN.Certificate.SharedKeys.v13625, maskMove77), (EN.Certificate.SharedKeys.v09859, maskMove90), (EN.Certificate.SharedKeys.v13031, maskMove91), (EN.Certificate.SharedKeys.v13459, maskMove92), (EN.Certificate.SharedKeys.v13827, maskMove93), (EN.Certificate.SharedKeys.v11120, maskMove80), (EN.Certificate.SharedKeys.v13831, maskMove81), (EN.Certificate.SharedKeys.v14724, maskMove84), (EN.Certificate.SharedKeys.v15047, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2628495) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02562, maskMove94), (EN.Certificate.SharedKeys.v05493, maskMove95), (EN.Certificate.SharedKeys.v07629, maskMove87), (EN.Certificate.SharedKeys.v07712, maskMove96), (EN.Certificate.SharedKeys.v10413, maskMove89), (EN.Certificate.SharedKeys.v09616, maskMove71), (EN.Certificate.SharedKeys.v10415, maskMove73), (EN.Certificate.SharedKeys.v12832, maskMove75), (EN.Certificate.SharedKeys.v13625, maskMove77), (EN.Certificate.SharedKeys.v09857, maskMove97), (EN.Certificate.SharedKeys.v13031, maskMove91), (EN.Certificate.SharedKeys.v11116, maskMove98), (EN.Certificate.SharedKeys.v13827, maskMove93), (EN.Certificate.SharedKeys.v13463, maskMove79), (EN.Certificate.SharedKeys.v13831, maskMove81), (EN.Certificate.SharedKeys.v14721, maskMove83), (EN.Certificate.SharedKeys.v15047, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-984611) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02556, maskMove69), (EN.Certificate.SharedKeys.v08298, maskMove99), (EN.Certificate.SharedKeys.v09857, maskMove97), (EN.Certificate.SharedKeys.v09859, maskMove90), (EN.Certificate.SharedKeys.v13031, maskMove91), (EN.Certificate.SharedKeys.v10374, maskMove100), (EN.Certificate.SharedKeys.v11116, maskMove98), (EN.Certificate.SharedKeys.v13459, maskMove92), (EN.Certificate.SharedKeys.v13827, maskMove93), (EN.Certificate.SharedKeys.v10379, maskMove78), (EN.Certificate.SharedKeys.v13463, maskMove79), (EN.Certificate.SharedKeys.v11120, maskMove80), (EN.Certificate.SharedKeys.v13831, maskMove81), (EN.Certificate.SharedKeys.v14650, maskMove82), (EN.Certificate.SharedKeys.v14721, maskMove83), (EN.Certificate.SharedKeys.v14724, maskMove84), (EN.Certificate.SharedKeys.v15047, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1225137) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02558, maskMove69), (EN.Certificate.SharedKeys.v06335, maskMove101), (EN.Certificate.SharedKeys.v07712, maskMove96), (EN.Certificate.SharedKeys.v09615, maskMove88), (EN.Certificate.SharedKeys.v10413, maskMove89), (EN.Certificate.SharedKeys.v12519, maskMove74), (EN.Certificate.SharedKeys.v12832, maskMove75), (EN.Certificate.SharedKeys.v12833, maskMove76), (EN.Certificate.SharedKeys.v13625, maskMove77), (EN.Certificate.SharedKeys.v10374, maskMove100), (EN.Certificate.SharedKeys.v11116, maskMove98), (EN.Certificate.SharedKeys.v13459, maskMove92), (EN.Certificate.SharedKeys.v13827, maskMove93), (EN.Certificate.SharedKeys.v14650, maskMove82), (EN.Certificate.SharedKeys.v14721, maskMove83), (EN.Certificate.SharedKeys.v14724, maskMove84), (EN.Certificate.SharedKeys.v15047, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-731511) 16777216, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06339, maskMove0), (EN.Certificate.SharedKeys.v16569, maskMove61), (EN.Certificate.SharedKeys.v17341, maskMove62), (EN.Certificate.SharedKeys.v18663, maskMove2), (EN.Certificate.SharedKeys.v19639, maskMove4), (EN.Certificate.SharedKeys.v18730, maskMove34), (EN.Certificate.SharedKeys.v19751, maskMove36), (EN.Certificate.SharedKeys.v22989, maskMove6), (EN.Certificate.SharedKeys.v23352, maskMove8), (EN.Certificate.SharedKeys.v22220, maskMove50), (EN.Certificate.SharedKeys.v24348, maskMove52), (EN.Certificate.SharedKeys.v25899, maskMove10), (EN.Certificate.SharedKeys.v26877, maskMove12), (EN.Certificate.SharedKeys.v26312, maskMove38), (EN.Certificate.SharedKeys.v27103, maskMove40), (EN.Certificate.SharedKeys.v30575, maskMove14), (EN.Certificate.SharedKeys.v31085, maskMove16), (EN.Certificate.SharedKeys.v25177, maskMove58), (EN.Certificate.SharedKeys.v25362, maskMove102), (EN.Certificate.SharedKeys.v28346, maskMove18), (EN.Certificate.SharedKeys.v29003, maskMove103), (EN.Certificate.SharedKeys.v28573, maskMove42), (EN.Certificate.SharedKeys.v29254, maskMove44), (EN.Certificate.SharedKeys.v31463, maskMove22), (EN.Certificate.SharedKeys.v31837, maskMove24), (EN.Certificate.SharedKeys.v32200, maskMove54), (EN.Certificate.SharedKeys.v32698, maskMove56), (EN.Certificate.SharedKeys.v33151, maskMove26), (EN.Certificate.SharedKeys.v33295, maskMove28), (EN.Certificate.SharedKeys.v33367, maskMove104), (EN.Certificate.SharedKeys.v33508, maskMove48), (EN.Certificate.SharedKeys.v33652, maskMove30), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3217935) 67108864, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06338, maskMove0), (EN.Certificate.SharedKeys.v16933, maskMove1), (EN.Certificate.SharedKeys.v17341, maskMove2), (EN.Certificate.SharedKeys.v19453, maskMove3), (EN.Certificate.SharedKeys.v19639, maskMove4), (EN.Certificate.SharedKeys.v19535, maskMove5), (EN.Certificate.SharedKeys.v19751, maskMove6), (EN.Certificate.SharedKeys.v23262, maskMove7), (EN.Certificate.SharedKeys.v23352, maskMove8), (EN.Certificate.SharedKeys.v24225, maskMove9), (EN.Certificate.SharedKeys.v24348, maskMove10), (EN.Certificate.SharedKeys.v26624, maskMove11), (EN.Certificate.SharedKeys.v26877, maskMove12), (EN.Certificate.SharedKeys.v27005, maskMove13), (EN.Certificate.SharedKeys.v27103, maskMove14), (EN.Certificate.SharedKeys.v31001, maskMove15), (EN.Certificate.SharedKeys.v31085, maskMove16), (EN.Certificate.SharedKeys.v24886, maskMove17), (EN.Certificate.SharedKeys.v25362, maskMove18), (EN.Certificate.SharedKeys.v27813, maskMove19), (EN.Certificate.SharedKeys.v29003, maskMove20), (EN.Certificate.SharedKeys.v29122, maskMove21), (EN.Certificate.SharedKeys.v29254, maskMove22), (EN.Certificate.SharedKeys.v31753, maskMove23), (EN.Certificate.SharedKeys.v31837, maskMove24), (EN.Certificate.SharedKeys.v32632, maskMove25), (EN.Certificate.SharedKeys.v32698, maskMove26), (EN.Certificate.SharedKeys.v33217, maskMove27), (EN.Certificate.SharedKeys.v33295, maskMove28), (EN.Certificate.SharedKeys.v33430, maskMove29), (EN.Certificate.SharedKeys.v33508, maskMove30), (EN.Certificate.SharedKeys.v33730, maskMove31), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-121817) 4194304, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06337, maskMove0), (EN.Certificate.SharedKeys.v18027, maskMove33), (EN.Certificate.SharedKeys.v18663, maskMove34), (EN.Certificate.SharedKeys.v19453, maskMove3), (EN.Certificate.SharedKeys.v19639, maskMove4), (EN.Certificate.SharedKeys.v22733, maskMove35), (EN.Certificate.SharedKeys.v22989, maskMove36), (EN.Certificate.SharedKeys.v23262, maskMove7), (EN.Certificate.SharedKeys.v23352, maskMove8), (EN.Certificate.SharedKeys.v24765, maskMove37), (EN.Certificate.SharedKeys.v25899, maskMove38), (EN.Certificate.SharedKeys.v26624, maskMove11), (EN.Certificate.SharedKeys.v26877, maskMove12), (EN.Certificate.SharedKeys.v30503, maskMove39), (EN.Certificate.SharedKeys.v30575, maskMove40), (EN.Certificate.SharedKeys.v31001, maskMove15), (EN.Certificate.SharedKeys.v31085, maskMove16), (EN.Certificate.SharedKeys.v27465, maskMove41), (EN.Certificate.SharedKeys.v28346, maskMove42), (EN.Certificate.SharedKeys.v27813, maskMove19), (EN.Certificate.SharedKeys.v29003, maskMove20), (EN.Certificate.SharedKeys.v31391, maskMove43), (EN.Certificate.SharedKeys.v31463, maskMove44), (EN.Certificate.SharedKeys.v31753, maskMove23), (EN.Certificate.SharedKeys.v31837, maskMove24), (EN.Certificate.SharedKeys.v33109, maskMove45), (EN.Certificate.SharedKeys.v33151, maskMove46), (EN.Certificate.SharedKeys.v33217, maskMove27), (EN.Certificate.SharedKeys.v33295, maskMove28), (EN.Certificate.SharedKeys.v33574, maskMove47), (EN.Certificate.SharedKeys.v33652, maskMove48), (EN.Certificate.SharedKeys.v33730, maskMove31), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-486831) 16777216, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06336, maskMove0), (EN.Certificate.SharedKeys.v18464, maskMove49), (EN.Certificate.SharedKeys.v18730, maskMove50), (EN.Certificate.SharedKeys.v19535, maskMove5), (EN.Certificate.SharedKeys.v19751, maskMove6), (EN.Certificate.SharedKeys.v22733, maskMove35), (EN.Certificate.SharedKeys.v22989, maskMove36), (EN.Certificate.SharedKeys.v23262, maskMove7), (EN.Certificate.SharedKeys.v23352, maskMove8), (EN.Certificate.SharedKeys.v26103, maskMove51), (EN.Certificate.SharedKeys.v26312, maskMove52), (EN.Certificate.SharedKeys.v27005, maskMove13), (EN.Certificate.SharedKeys.v27103, maskMove14), (EN.Certificate.SharedKeys.v30503, maskMove39), (EN.Certificate.SharedKeys.v30575, maskMove40), (EN.Certificate.SharedKeys.v31001, maskMove15), (EN.Certificate.SharedKeys.v31085, maskMove16), (EN.Certificate.SharedKeys.v28463, maskMove53), (EN.Certificate.SharedKeys.v28573, maskMove54), (EN.Certificate.SharedKeys.v29122, maskMove21), (EN.Certificate.SharedKeys.v29254, maskMove22), (EN.Certificate.SharedKeys.v31391, maskMove43), (EN.Certificate.SharedKeys.v31463, maskMove44), (EN.Certificate.SharedKeys.v31753, maskMove23), (EN.Certificate.SharedKeys.v31837, maskMove24), (EN.Certificate.SharedKeys.v33329, maskMove55), (EN.Certificate.SharedKeys.v33367, maskMove56), (EN.Certificate.SharedKeys.v33430, maskMove29), (EN.Certificate.SharedKeys.v33508, maskMove30), (EN.Certificate.SharedKeys.v33574, maskMove47), (EN.Certificate.SharedKeys.v33652, maskMove48), (EN.Certificate.SharedKeys.v33730, maskMove31), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-850699) 33554432, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06335, maskMove0), (EN.Certificate.SharedKeys.v21818, maskMove57), (EN.Certificate.SharedKeys.v22220, maskMove58), (EN.Certificate.SharedKeys.v24225, maskMove9), (EN.Certificate.SharedKeys.v24348, maskMove10), (EN.Certificate.SharedKeys.v24765, maskMove37), (EN.Certificate.SharedKeys.v25899, maskMove38), (EN.Certificate.SharedKeys.v26624, maskMove11), (EN.Certificate.SharedKeys.v26877, maskMove12), (EN.Certificate.SharedKeys.v26103, maskMove51), (EN.Certificate.SharedKeys.v26312, maskMove52), (EN.Certificate.SharedKeys.v27005, maskMove13), (EN.Certificate.SharedKeys.v27103, maskMove14), (EN.Certificate.SharedKeys.v30503, maskMove39), (EN.Certificate.SharedKeys.v30575, maskMove40), (EN.Certificate.SharedKeys.v31001, maskMove15), (EN.Certificate.SharedKeys.v31085, maskMove16), (EN.Certificate.SharedKeys.v32151, maskMove59), (EN.Certificate.SharedKeys.v32200, maskMove60), (EN.Certificate.SharedKeys.v32632, maskMove25), (EN.Certificate.SharedKeys.v32698, maskMove26), (EN.Certificate.SharedKeys.v33109, maskMove45), (EN.Certificate.SharedKeys.v33151, maskMove46), (EN.Certificate.SharedKeys.v33217, maskMove27), (EN.Certificate.SharedKeys.v33295, maskMove28), (EN.Certificate.SharedKeys.v33329, maskMove55), (EN.Certificate.SharedKeys.v33367, maskMove56), (EN.Certificate.SharedKeys.v33430, maskMove29), (EN.Certificate.SharedKeys.v33508, maskMove30), (EN.Certificate.SharedKeys.v33574, maskMove47), (EN.Certificate.SharedKeys.v33652, maskMove48), (EN.Certificate.SharedKeys.v33730, maskMove31), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-594961) 16777216, #[(⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06334, maskMove0), (EN.Certificate.SharedKeys.v24675, maskMove61), (EN.Certificate.SharedKeys.v25177, maskMove62), (EN.Certificate.SharedKeys.v24886, maskMove17), (EN.Certificate.SharedKeys.v25362, maskMove18), (EN.Certificate.SharedKeys.v27465, maskMove41), (EN.Certificate.SharedKeys.v28346, maskMove42), (EN.Certificate.SharedKeys.v27813, maskMove19), (EN.Certificate.SharedKeys.v29003, maskMove20), (EN.Certificate.SharedKeys.v28463, maskMove53), (EN.Certificate.SharedKeys.v28573, maskMove54), (EN.Certificate.SharedKeys.v29122, maskMove21), (EN.Certificate.SharedKeys.v29254, maskMove22), (EN.Certificate.SharedKeys.v31391, maskMove43), (EN.Certificate.SharedKeys.v31463, maskMove44), (EN.Certificate.SharedKeys.v31753, maskMove23), (EN.Certificate.SharedKeys.v31837, maskMove24), (EN.Certificate.SharedKeys.v32151, maskMove59), (EN.Certificate.SharedKeys.v32200, maskMove60), (EN.Certificate.SharedKeys.v32632, maskMove25), (EN.Certificate.SharedKeys.v32698, maskMove26), (EN.Certificate.SharedKeys.v33109, maskMove45), (EN.Certificate.SharedKeys.v33151, maskMove46), (EN.Certificate.SharedKeys.v33217, maskMove27), (EN.Certificate.SharedKeys.v33295, maskMove28), (EN.Certificate.SharedKeys.v33329, maskMove55), (EN.Certificate.SharedKeys.v33367, maskMove56), (EN.Certificate.SharedKeys.v33430, maskMove29), (EN.Certificate.SharedKeys.v33508, maskMove30), (EN.Certificate.SharedKeys.v33574, maskMove47), (EN.Certificate.SharedKeys.v33652, maskMove48), (EN.Certificate.SharedKeys.v33730, maskMove31), (EN.Certificate.SharedKeys.v33821, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-26313) 1048576, #[(⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02595, maskMove63), (EN.Certificate.SharedKeys.v06346, maskMove64), (EN.Certificate.SharedKeys.v07721, maskMove65), (EN.Certificate.SharedKeys.v09649, maskMove66), (EN.Certificate.SharedKeys.v10436, maskMove67), (EN.Certificate.SharedKeys.v12532, maskMove68), (EN.Certificate.SharedKeys.v12846, maskMove69), (EN.Certificate.SharedKeys.v12857, maskMove70), (EN.Certificate.SharedKeys.v13645, maskMove71), (EN.Certificate.SharedKeys.v10365, maskMove72), (EN.Certificate.SharedKeys.v11087, maskMove73), (EN.Certificate.SharedKeys.v13470, maskMove74), (EN.Certificate.SharedKeys.v13844, maskMove75), (EN.Certificate.SharedKeys.v14657, maskMove76), (EN.Certificate.SharedKeys.v14731, maskMove77), (EN.Certificate.SharedKeys.v14774, maskMove78), (EN.Certificate.SharedKeys.v15060, maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-29891) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02604, maskMove63), (EN.Certificate.SharedKeys.v05508, maskMove80), (EN.Certificate.SharedKeys.v07641, maskMove81), (EN.Certificate.SharedKeys.v07721, maskMove65), (EN.Certificate.SharedKeys.v10436, maskMove67), (EN.Certificate.SharedKeys.v09634, maskMove82), (EN.Certificate.SharedKeys.v10455, maskMove83), (EN.Certificate.SharedKeys.v12846, maskMove69), (EN.Certificate.SharedKeys.v13645, maskMove71), (EN.Certificate.SharedKeys.v09810, maskMove84), (EN.Certificate.SharedKeys.v13039, maskMove85), (EN.Certificate.SharedKeys.v11087, maskMove73), (EN.Certificate.SharedKeys.v13844, maskMove75), (EN.Certificate.SharedKeys.v13506, maskMove86), (EN.Certificate.SharedKeys.v13882, maskMove87), (EN.Certificate.SharedKeys.v14731, maskMove77), (EN.Certificate.SharedKeys.v15060, maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-37199) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02599, maskMove63), (EN.Certificate.SharedKeys.v05528, maskMove88), (EN.Certificate.SharedKeys.v07641, maskMove81), (EN.Certificate.SharedKeys.v09649, maskMove66), (EN.Certificate.SharedKeys.v10436, maskMove67), (EN.Certificate.SharedKeys.v07744, maskMove89), (EN.Certificate.SharedKeys.v10455, maskMove83), (EN.Certificate.SharedKeys.v12857, maskMove70), (EN.Certificate.SharedKeys.v13645, maskMove71), (EN.Certificate.SharedKeys.v09878, maskMove90), (EN.Certificate.SharedKeys.v13039, maskMove85), (EN.Certificate.SharedKeys.v13470, maskMove74), (EN.Certificate.SharedKeys.v13844, maskMove75), (EN.Certificate.SharedKeys.v11157, maskMove91), (EN.Certificate.SharedKeys.v13882, maskMove87), (EN.Certificate.SharedKeys.v14774, maskMove78), (EN.Certificate.SharedKeys.v15060, maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-261573) 16777216, #[(⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02593, maskMove63), (EN.Certificate.SharedKeys.v08250, maskMove92), (EN.Certificate.SharedKeys.v09810, maskMove84), (EN.Certificate.SharedKeys.v09878, maskMove90), (EN.Certificate.SharedKeys.v13039, maskMove85), (EN.Certificate.SharedKeys.v10365, maskMove72), (EN.Certificate.SharedKeys.v11087, maskMove73), (EN.Certificate.SharedKeys.v13470, maskMove74), (EN.Certificate.SharedKeys.v13844, maskMove75), (EN.Certificate.SharedKeys.v10388, maskMove93), (EN.Certificate.SharedKeys.v13506, maskMove86), (EN.Certificate.SharedKeys.v11157, maskMove91), (EN.Certificate.SharedKeys.v13882, maskMove87), (EN.Certificate.SharedKeys.v14657, maskMove76), (EN.Certificate.SharedKeys.v14731, maskMove77), (EN.Certificate.SharedKeys.v14774, maskMove78), (EN.Certificate.SharedKeys.v15060, maskMove79)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2328271) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02594, maskMove63), (EN.Certificate.SharedKeys.v06356, maskMove94), (EN.Certificate.SharedKeys.v09634, maskMove82), (EN.Certificate.SharedKeys.v07744, maskMove89), (EN.Certificate.SharedKeys.v10455, maskMove83), (EN.Certificate.SharedKeys.v12532, maskMove68), (EN.Certificate.SharedKeys.v12846, maskMove69), (EN.Certificate.SharedKeys.v12857, maskMove70), (EN.Certificate.SharedKeys.v13645, maskMove71), (EN.Certificate.SharedKeys.v10388, maskMove93), (EN.Certificate.SharedKeys.v13506, maskMove86), (EN.Certificate.SharedKeys.v11157, maskMove91), (EN.Certificate.SharedKeys.v13882, maskMove87), (EN.Certificate.SharedKeys.v14657, maskMove76), (EN.Certificate.SharedKeys.v14731, maskMove77), (EN.Certificate.SharedKeys.v14774, maskMove78), (EN.Certificate.SharedKeys.v15060, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-7607021) 67108864, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06346, maskMove0), (EN.Certificate.SharedKeys.v16570, maskMove95), (EN.Certificate.SharedKeys.v17342, maskMove2), (EN.Certificate.SharedKeys.v18666, maskMove34), (EN.Certificate.SharedKeys.v19641, maskMove4), (EN.Certificate.SharedKeys.v18728, maskMove50), (EN.Certificate.SharedKeys.v19748, maskMove6), (EN.Certificate.SharedKeys.v22990, maskMove36), (EN.Certificate.SharedKeys.v23354, maskMove8), (EN.Certificate.SharedKeys.v22221, maskMove58), (EN.Certificate.SharedKeys.v24350, maskMove10), (EN.Certificate.SharedKeys.v25903, maskMove38), (EN.Certificate.SharedKeys.v26880, maskMove12), (EN.Certificate.SharedKeys.v26305, maskMove52), (EN.Certificate.SharedKeys.v27098, maskMove14), (EN.Certificate.SharedKeys.v30576, maskMove40), (EN.Certificate.SharedKeys.v31086, maskMove16), (EN.Certificate.SharedKeys.v25178, maskMove62), (EN.Certificate.SharedKeys.v25364, maskMove18), (EN.Certificate.SharedKeys.v28347, maskMove42), (EN.Certificate.SharedKeys.v29005, maskMove20), (EN.Certificate.SharedKeys.v28568, maskMove54), (EN.Certificate.SharedKeys.v29249, maskMove22), (EN.Certificate.SharedKeys.v31464, maskMove44), (EN.Certificate.SharedKeys.v31838, maskMove24), (EN.Certificate.SharedKeys.v32201, maskMove60), (EN.Certificate.SharedKeys.v32699, maskMove26), (EN.Certificate.SharedKeys.v33152, maskMove46), (EN.Certificate.SharedKeys.v33296, maskMove28), (EN.Certificate.SharedKeys.v33368, maskMove96), (EN.Certificate.SharedKeys.v33509, maskMove30), (EN.Certificate.SharedKeys.v33653, maskMove48), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2936935) 33554432, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06345, maskMove0), (EN.Certificate.SharedKeys.v16934, maskMove1), (EN.Certificate.SharedKeys.v17342, maskMove2), (EN.Certificate.SharedKeys.v19454, maskMove3), (EN.Certificate.SharedKeys.v19641, maskMove4), (EN.Certificate.SharedKeys.v19530, maskMove5), (EN.Certificate.SharedKeys.v19748, maskMove6), (EN.Certificate.SharedKeys.v23263, maskMove7), (EN.Certificate.SharedKeys.v23354, maskMove8), (EN.Certificate.SharedKeys.v24228, maskMove9), (EN.Certificate.SharedKeys.v24350, maskMove10), (EN.Certificate.SharedKeys.v26627, maskMove11), (EN.Certificate.SharedKeys.v26880, maskMove12), (EN.Certificate.SharedKeys.v27001, maskMove97), (EN.Certificate.SharedKeys.v27098, maskMove14), (EN.Certificate.SharedKeys.v31002, maskMove15), (EN.Certificate.SharedKeys.v31086, maskMove16), (EN.Certificate.SharedKeys.v24888, maskMove17), (EN.Certificate.SharedKeys.v25364, maskMove18), (EN.Certificate.SharedKeys.v27815, maskMove19), (EN.Certificate.SharedKeys.v29005, maskMove20), (EN.Certificate.SharedKeys.v29117, maskMove21), (EN.Certificate.SharedKeys.v29249, maskMove22), (EN.Certificate.SharedKeys.v31754, maskMove23), (EN.Certificate.SharedKeys.v31838, maskMove24), (EN.Certificate.SharedKeys.v32633, maskMove25), (EN.Certificate.SharedKeys.v32699, maskMove26), (EN.Certificate.SharedKeys.v33218, maskMove27), (EN.Certificate.SharedKeys.v33296, maskMove28), (EN.Certificate.SharedKeys.v33431, maskMove29), (EN.Certificate.SharedKeys.v33509, maskMove30), (EN.Certificate.SharedKeys.v33731, maskMove31), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-346549) 33554432, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06344, maskMove0), (EN.Certificate.SharedKeys.v18033, maskMove33), (EN.Certificate.SharedKeys.v18666, maskMove34), (EN.Certificate.SharedKeys.v19454, maskMove3), (EN.Certificate.SharedKeys.v19641, maskMove4), (EN.Certificate.SharedKeys.v22734, maskMove35), (EN.Certificate.SharedKeys.v22990, maskMove36), (EN.Certificate.SharedKeys.v23263, maskMove7), (EN.Certificate.SharedKeys.v23354, maskMove8), (EN.Certificate.SharedKeys.v24772, maskMove37), (EN.Certificate.SharedKeys.v25903, maskMove38), (EN.Certificate.SharedKeys.v26627, maskMove11), (EN.Certificate.SharedKeys.v26880, maskMove12), (EN.Certificate.SharedKeys.v30504, maskMove39), (EN.Certificate.SharedKeys.v30576, maskMove40), (EN.Certificate.SharedKeys.v31002, maskMove15), (EN.Certificate.SharedKeys.v31086, maskMove16), (EN.Certificate.SharedKeys.v27470, maskMove41), (EN.Certificate.SharedKeys.v28347, maskMove42), (EN.Certificate.SharedKeys.v27815, maskMove19), (EN.Certificate.SharedKeys.v29005, maskMove20), (EN.Certificate.SharedKeys.v31392, maskMove43), (EN.Certificate.SharedKeys.v31464, maskMove44), (EN.Certificate.SharedKeys.v31754, maskMove23), (EN.Certificate.SharedKeys.v31838, maskMove24), (EN.Certificate.SharedKeys.v33110, maskMove45), (EN.Certificate.SharedKeys.v33152, maskMove46), (EN.Certificate.SharedKeys.v33218, maskMove27), (EN.Certificate.SharedKeys.v33296, maskMove28), (EN.Certificate.SharedKeys.v33575, maskMove47), (EN.Certificate.SharedKeys.v33653, maskMove48), (EN.Certificate.SharedKeys.v33731, maskMove31), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4716311) 67108864, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06343, maskMove0), (EN.Certificate.SharedKeys.v18455, maskMove49), (EN.Certificate.SharedKeys.v18728, maskMove50), (EN.Certificate.SharedKeys.v19530, maskMove5), (EN.Certificate.SharedKeys.v19748, maskMove6), (EN.Certificate.SharedKeys.v22734, maskMove35), (EN.Certificate.SharedKeys.v22990, maskMove36), (EN.Certificate.SharedKeys.v23263, maskMove7), (EN.Certificate.SharedKeys.v23354, maskMove8), (EN.Certificate.SharedKeys.v26089, maskMove51), (EN.Certificate.SharedKeys.v26305, maskMove52), (EN.Certificate.SharedKeys.v27001, maskMove97), (EN.Certificate.SharedKeys.v27098, maskMove14), (EN.Certificate.SharedKeys.v30504, maskMove39), (EN.Certificate.SharedKeys.v30576, maskMove40), (EN.Certificate.SharedKeys.v31002, maskMove15), (EN.Certificate.SharedKeys.v31086, maskMove16), (EN.Certificate.SharedKeys.v28458, maskMove53), (EN.Certificate.SharedKeys.v28568, maskMove54), (EN.Certificate.SharedKeys.v29117, maskMove21), (EN.Certificate.SharedKeys.v29249, maskMove22), (EN.Certificate.SharedKeys.v31392, maskMove43), (EN.Certificate.SharedKeys.v31464, maskMove44), (EN.Certificate.SharedKeys.v31754, maskMove23), (EN.Certificate.SharedKeys.v31838, maskMove24), (EN.Certificate.SharedKeys.v33330, maskMove98), (EN.Certificate.SharedKeys.v33368, maskMove96), (EN.Certificate.SharedKeys.v33431, maskMove29), (EN.Certificate.SharedKeys.v33509, maskMove30), (EN.Certificate.SharedKeys.v33575, maskMove47), (EN.Certificate.SharedKeys.v33653, maskMove48), (EN.Certificate.SharedKeys.v33731, maskMove31), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-9093239) 67108864, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06342, maskMove0), (EN.Certificate.SharedKeys.v21819, maskMove57), (EN.Certificate.SharedKeys.v22221, maskMove58), (EN.Certificate.SharedKeys.v24228, maskMove9), (EN.Certificate.SharedKeys.v24350, maskMove10), (EN.Certificate.SharedKeys.v24772, maskMove37), (EN.Certificate.SharedKeys.v25903, maskMove38), (EN.Certificate.SharedKeys.v26627, maskMove11), (EN.Certificate.SharedKeys.v26880, maskMove12), (EN.Certificate.SharedKeys.v26089, maskMove51), (EN.Certificate.SharedKeys.v26305, maskMove52), (EN.Certificate.SharedKeys.v27001, maskMove97), (EN.Certificate.SharedKeys.v27098, maskMove14), (EN.Certificate.SharedKeys.v30504, maskMove39), (EN.Certificate.SharedKeys.v30576, maskMove40), (EN.Certificate.SharedKeys.v31002, maskMove15), (EN.Certificate.SharedKeys.v31086, maskMove16), (EN.Certificate.SharedKeys.v32152, maskMove99), (EN.Certificate.SharedKeys.v32201, maskMove60), (EN.Certificate.SharedKeys.v32633, maskMove25), (EN.Certificate.SharedKeys.v32699, maskMove26), (EN.Certificate.SharedKeys.v33110, maskMove45), (EN.Certificate.SharedKeys.v33152, maskMove46), (EN.Certificate.SharedKeys.v33218, maskMove27), (EN.Certificate.SharedKeys.v33296, maskMove28), (EN.Certificate.SharedKeys.v33330, maskMove98), (EN.Certificate.SharedKeys.v33368, maskMove96), (EN.Certificate.SharedKeys.v33431, maskMove29), (EN.Certificate.SharedKeys.v33509, maskMove30), (EN.Certificate.SharedKeys.v33575, maskMove47), (EN.Certificate.SharedKeys.v33653, maskMove48), (EN.Certificate.SharedKeys.v33731, maskMove31), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4349861) 67108864, #[(⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06341, maskMove0), (EN.Certificate.SharedKeys.v24676, maskMove61), (EN.Certificate.SharedKeys.v25178, maskMove62), (EN.Certificate.SharedKeys.v24888, maskMove17), (EN.Certificate.SharedKeys.v25364, maskMove18), (EN.Certificate.SharedKeys.v27470, maskMove41), (EN.Certificate.SharedKeys.v28347, maskMove42), (EN.Certificate.SharedKeys.v27815, maskMove19), (EN.Certificate.SharedKeys.v29005, maskMove20), (EN.Certificate.SharedKeys.v28458, maskMove53), (EN.Certificate.SharedKeys.v28568, maskMove54), (EN.Certificate.SharedKeys.v29117, maskMove21), (EN.Certificate.SharedKeys.v29249, maskMove22), (EN.Certificate.SharedKeys.v31392, maskMove43), (EN.Certificate.SharedKeys.v31464, maskMove44), (EN.Certificate.SharedKeys.v31754, maskMove23), (EN.Certificate.SharedKeys.v31838, maskMove24), (EN.Certificate.SharedKeys.v32152, maskMove99), (EN.Certificate.SharedKeys.v32201, maskMove60), (EN.Certificate.SharedKeys.v32633, maskMove25), (EN.Certificate.SharedKeys.v32699, maskMove26), (EN.Certificate.SharedKeys.v33110, maskMove45), (EN.Certificate.SharedKeys.v33152, maskMove46), (EN.Certificate.SharedKeys.v33218, maskMove27), (EN.Certificate.SharedKeys.v33296, maskMove28), (EN.Certificate.SharedKeys.v33330, maskMove98), (EN.Certificate.SharedKeys.v33368, maskMove96), (EN.Certificate.SharedKeys.v33431, maskMove29), (EN.Certificate.SharedKeys.v33509, maskMove30), (EN.Certificate.SharedKeys.v33575, maskMove47), (EN.Certificate.SharedKeys.v33653, maskMove48), (EN.Certificate.SharedKeys.v33731, maskMove31), (EN.Certificate.SharedKeys.v33822, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07216
end
