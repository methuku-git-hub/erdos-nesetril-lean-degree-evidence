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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
public import ENReplay.Keys.P012
public import ENReplay.Keys.P017
public import ENReplay.Keys.P028
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07296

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
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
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
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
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
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-7152435) 67108864, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06384, maskMove0), (EN.Certificate.SharedKeys.v21806, maskMove1), (EN.Certificate.SharedKeys.v22211, maskMove2), (EN.Certificate.SharedKeys.v24225, maskMove3), (EN.Certificate.SharedKeys.v24353, maskMove4), (EN.Certificate.SharedKeys.v24791, maskMove5), (EN.Certificate.SharedKeys.v25914, maskMove6), (EN.Certificate.SharedKeys.v26637, maskMove7), (EN.Certificate.SharedKeys.v26890, maskMove8), (EN.Certificate.SharedKeys.v26100, maskMove9), (EN.Certificate.SharedKeys.v26307, maskMove10), (EN.Certificate.SharedKeys.v27005, maskMove11), (EN.Certificate.SharedKeys.v27108, maskMove12), (EN.Certificate.SharedKeys.v30515, maskMove13), (EN.Certificate.SharedKeys.v30582, maskMove14), (EN.Certificate.SharedKeys.v31013, maskMove15), (EN.Certificate.SharedKeys.v31092, maskMove16), (EN.Certificate.SharedKeys.v32128, maskMove17), (EN.Certificate.SharedKeys.v32207, maskMove18), (EN.Certificate.SharedKeys.v32639, maskMove19), (EN.Certificate.SharedKeys.v32705, maskMove20), (EN.Certificate.SharedKeys.v33116, maskMove21), (EN.Certificate.SharedKeys.v33158, maskMove22), (EN.Certificate.SharedKeys.v33224, maskMove23), (EN.Certificate.SharedKeys.v33302, maskMove24), (EN.Certificate.SharedKeys.v33333, maskMove25), (EN.Certificate.SharedKeys.v33371, maskMove26), (EN.Certificate.SharedKeys.v33437, maskMove27), (EN.Certificate.SharedKeys.v33515, maskMove28), (EN.Certificate.SharedKeys.v33581, maskMove29), (EN.Certificate.SharedKeys.v33659, maskMove30), (EN.Certificate.SharedKeys.v33737, maskMove31), (EN.Certificate.SharedKeys.v33828, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2334919) 33554432, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06383, maskMove0), (EN.Certificate.SharedKeys.v24690, maskMove33), (EN.Certificate.SharedKeys.v25186, maskMove34), (EN.Certificate.SharedKeys.v24910, maskMove35), (EN.Certificate.SharedKeys.v25386, maskMove36), (EN.Certificate.SharedKeys.v27495, maskMove37), (EN.Certificate.SharedKeys.v28357, maskMove38), (EN.Certificate.SharedKeys.v27840, maskMove39), (EN.Certificate.SharedKeys.v29030, maskMove40), (EN.Certificate.SharedKeys.v28468, maskMove41), (EN.Certificate.SharedKeys.v28578, maskMove42), (EN.Certificate.SharedKeys.v29127, maskMove43), (EN.Certificate.SharedKeys.v29259, maskMove44), (EN.Certificate.SharedKeys.v31403, maskMove45), (EN.Certificate.SharedKeys.v31470, maskMove46), (EN.Certificate.SharedKeys.v31765, maskMove47), (EN.Certificate.SharedKeys.v31844, maskMove48), (EN.Certificate.SharedKeys.v32128, maskMove17), (EN.Certificate.SharedKeys.v32207, maskMove18), (EN.Certificate.SharedKeys.v32639, maskMove19), (EN.Certificate.SharedKeys.v32705, maskMove20), (EN.Certificate.SharedKeys.v33116, maskMove21), (EN.Certificate.SharedKeys.v33158, maskMove22), (EN.Certificate.SharedKeys.v33224, maskMove23), (EN.Certificate.SharedKeys.v33302, maskMove24), (EN.Certificate.SharedKeys.v33333, maskMove25), (EN.Certificate.SharedKeys.v33371, maskMove26), (EN.Certificate.SharedKeys.v33437, maskMove27), (EN.Certificate.SharedKeys.v33515, maskMove28), (EN.Certificate.SharedKeys.v33581, maskMove29), (EN.Certificate.SharedKeys.v33659, maskMove30), (EN.Certificate.SharedKeys.v33737, maskMove31), (EN.Certificate.SharedKeys.v33828, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2207469) 16777216, #[(⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02684, maskMove49), (EN.Certificate.SharedKeys.v06395, maskMove50), (EN.Certificate.SharedKeys.v07820, maskMove51), (EN.Certificate.SharedKeys.v09697, maskMove52), (EN.Certificate.SharedKeys.v10562, maskMove53), (EN.Certificate.SharedKeys.v12563, maskMove54), (EN.Certificate.SharedKeys.v12905, maskMove55), (EN.Certificate.SharedKeys.v12937, maskMove56), (EN.Certificate.SharedKeys.v13744, maskMove57), (EN.Certificate.SharedKeys.v10398, maskMove58), (EN.Certificate.SharedKeys.v11194, maskMove59), (EN.Certificate.SharedKeys.v13590, maskMove60), (EN.Certificate.SharedKeys.v13963, maskMove61), (EN.Certificate.SharedKeys.v14671, maskMove62), (EN.Certificate.SharedKeys.v14855, maskMove63), (EN.Certificate.SharedKeys.v14806, maskMove64), (EN.Certificate.SharedKeys.v15091, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-197663) 8388608, #[(⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02693, maskMove49), (EN.Certificate.SharedKeys.v05571, maskMove66), (EN.Certificate.SharedKeys.v07669, maskMove67), (EN.Certificate.SharedKeys.v07820, maskMove51), (EN.Certificate.SharedKeys.v10562, maskMove53), (EN.Certificate.SharedKeys.v09662, maskMove68), (EN.Certificate.SharedKeys.v10588, maskMove69), (EN.Certificate.SharedKeys.v12905, maskMove55), (EN.Certificate.SharedKeys.v13744, maskMove57), (EN.Certificate.SharedKeys.v09922, maskMove70), (EN.Certificate.SharedKeys.v13076, maskMove71), (EN.Certificate.SharedKeys.v11194, maskMove59), (EN.Certificate.SharedKeys.v13963, maskMove61), (EN.Certificate.SharedKeys.v13485, maskMove72), (EN.Certificate.SharedKeys.v13908, maskMove73), (EN.Certificate.SharedKeys.v14855, maskMove63), (EN.Certificate.SharedKeys.v15091, maskMove65)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-30239) 33554432, #[(⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02688, maskMove49), (EN.Certificate.SharedKeys.v05598, maskMove74), (EN.Certificate.SharedKeys.v07669, maskMove67), (EN.Certificate.SharedKeys.v09697, maskMove52), (EN.Certificate.SharedKeys.v10562, maskMove53), (EN.Certificate.SharedKeys.v07763, maskMove75), (EN.Certificate.SharedKeys.v10588, maskMove69), (EN.Certificate.SharedKeys.v12937, maskMove56), (EN.Certificate.SharedKeys.v13744, maskMove57), (EN.Certificate.SharedKeys.v09843, maskMove76), (EN.Certificate.SharedKeys.v13076, maskMove71), (EN.Certificate.SharedKeys.v13590, maskMove60), (EN.Certificate.SharedKeys.v13963, maskMove61), (EN.Certificate.SharedKeys.v11096, maskMove77), (EN.Certificate.SharedKeys.v13908, maskMove73), (EN.Certificate.SharedKeys.v14806, maskMove64), (EN.Certificate.SharedKeys.v15091, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1681481) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02682, maskMove49), (EN.Certificate.SharedKeys.v08262, maskMove78), (EN.Certificate.SharedKeys.v09922, maskMove70), (EN.Certificate.SharedKeys.v09843, maskMove76), (EN.Certificate.SharedKeys.v13076, maskMove71), (EN.Certificate.SharedKeys.v10398, maskMove58), (EN.Certificate.SharedKeys.v11194, maskMove59), (EN.Certificate.SharedKeys.v13590, maskMove60), (EN.Certificate.SharedKeys.v13963, maskMove61), (EN.Certificate.SharedKeys.v10289, maskMove79), (EN.Certificate.SharedKeys.v13485, maskMove72), (EN.Certificate.SharedKeys.v11096, maskMove77), (EN.Certificate.SharedKeys.v13908, maskMove73), (EN.Certificate.SharedKeys.v14671, maskMove62), (EN.Certificate.SharedKeys.v14855, maskMove63), (EN.Certificate.SharedKeys.v14806, maskMove64), (EN.Certificate.SharedKeys.v15091, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1085515) 67108864, #[(⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02683, maskMove49), (EN.Certificate.SharedKeys.v06237, maskMove80), (EN.Certificate.SharedKeys.v09662, maskMove68), (EN.Certificate.SharedKeys.v07763, maskMove75), (EN.Certificate.SharedKeys.v10588, maskMove69), (EN.Certificate.SharedKeys.v12563, maskMove54), (EN.Certificate.SharedKeys.v12905, maskMove55), (EN.Certificate.SharedKeys.v12937, maskMove56), (EN.Certificate.SharedKeys.v13744, maskMove57), (EN.Certificate.SharedKeys.v10289, maskMove79), (EN.Certificate.SharedKeys.v13485, maskMove72), (EN.Certificate.SharedKeys.v11096, maskMove77), (EN.Certificate.SharedKeys.v13908, maskMove73), (EN.Certificate.SharedKeys.v14671, maskMove62), (EN.Certificate.SharedKeys.v14855, maskMove63), (EN.Certificate.SharedKeys.v14806, maskMove64), (EN.Certificate.SharedKeys.v15091, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3559733) 67108864, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06395, maskMove0), (EN.Certificate.SharedKeys.v16577, maskMove81), (EN.Certificate.SharedKeys.v17350, maskMove82), (EN.Certificate.SharedKeys.v18671, maskMove83), (EN.Certificate.SharedKeys.v19656, maskMove84), (EN.Certificate.SharedKeys.v18733, maskMove85), (EN.Certificate.SharedKeys.v19757, maskMove86), (EN.Certificate.SharedKeys.v23001, maskMove87), (EN.Certificate.SharedKeys.v23365, maskMove88), (EN.Certificate.SharedKeys.v22215, maskMove2), (EN.Certificate.SharedKeys.v24356, maskMove4), (EN.Certificate.SharedKeys.v25911, maskMove6), (EN.Certificate.SharedKeys.v26893, maskMove8), (EN.Certificate.SharedKeys.v26310, maskMove10), (EN.Certificate.SharedKeys.v27111, maskMove12), (EN.Certificate.SharedKeys.v30583, maskMove14), (EN.Certificate.SharedKeys.v31093, maskMove16), (EN.Certificate.SharedKeys.v25188, maskMove34), (EN.Certificate.SharedKeys.v25388, maskMove36), (EN.Certificate.SharedKeys.v28360, maskMove38), (EN.Certificate.SharedKeys.v29033, maskMove40), (EN.Certificate.SharedKeys.v28581, maskMove42), (EN.Certificate.SharedKeys.v29262, maskMove44), (EN.Certificate.SharedKeys.v31471, maskMove46), (EN.Certificate.SharedKeys.v31845, maskMove48), (EN.Certificate.SharedKeys.v32208, maskMove18), (EN.Certificate.SharedKeys.v32706, maskMove20), (EN.Certificate.SharedKeys.v33159, maskMove22), (EN.Certificate.SharedKeys.v33303, maskMove24), (EN.Certificate.SharedKeys.v33372, maskMove26), (EN.Certificate.SharedKeys.v33516, maskMove28), (EN.Certificate.SharedKeys.v33660, maskMove30), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-47331) 524288, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06394, maskMove0), (EN.Certificate.SharedKeys.v16953, maskMove89), (EN.Certificate.SharedKeys.v17350, maskMove82), (EN.Certificate.SharedKeys.v19463, maskMove90), (EN.Certificate.SharedKeys.v19656, maskMove84), (EN.Certificate.SharedKeys.v19545, maskMove91), (EN.Certificate.SharedKeys.v19757, maskMove86), (EN.Certificate.SharedKeys.v23274, maskMove92), (EN.Certificate.SharedKeys.v23365, maskMove88), (EN.Certificate.SharedKeys.v24230, maskMove3), (EN.Certificate.SharedKeys.v24356, maskMove4), (EN.Certificate.SharedKeys.v26640, maskMove7), (EN.Certificate.SharedKeys.v26893, maskMove8), (EN.Certificate.SharedKeys.v27008, maskMove11), (EN.Certificate.SharedKeys.v27111, maskMove12), (EN.Certificate.SharedKeys.v31015, maskMove15), (EN.Certificate.SharedKeys.v31093, maskMove16), (EN.Certificate.SharedKeys.v24914, maskMove35), (EN.Certificate.SharedKeys.v25388, maskMove36), (EN.Certificate.SharedKeys.v27845, maskMove39), (EN.Certificate.SharedKeys.v29033, maskMove40), (EN.Certificate.SharedKeys.v29130, maskMove43), (EN.Certificate.SharedKeys.v29262, maskMove44), (EN.Certificate.SharedKeys.v31767, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove48), (EN.Certificate.SharedKeys.v32640, maskMove19), (EN.Certificate.SharedKeys.v32706, maskMove20), (EN.Certificate.SharedKeys.v33225, maskMove23), (EN.Certificate.SharedKeys.v33303, maskMove24), (EN.Certificate.SharedKeys.v33438, maskMove27), (EN.Certificate.SharedKeys.v33516, maskMove28), (EN.Certificate.SharedKeys.v33738, maskMove31), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-6396087) 67108864, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06393, maskMove0), (EN.Certificate.SharedKeys.v18038, maskMove93), (EN.Certificate.SharedKeys.v18671, maskMove83), (EN.Certificate.SharedKeys.v19463, maskMove90), (EN.Certificate.SharedKeys.v19656, maskMove84), (EN.Certificate.SharedKeys.v22745, maskMove94), (EN.Certificate.SharedKeys.v23001, maskMove87), (EN.Certificate.SharedKeys.v23274, maskMove92), (EN.Certificate.SharedKeys.v23365, maskMove88), (EN.Certificate.SharedKeys.v24776, maskMove5), (EN.Certificate.SharedKeys.v25911, maskMove6), (EN.Certificate.SharedKeys.v26640, maskMove7), (EN.Certificate.SharedKeys.v26893, maskMove8), (EN.Certificate.SharedKeys.v30517, maskMove13), (EN.Certificate.SharedKeys.v30583, maskMove14), (EN.Certificate.SharedKeys.v31015, maskMove15), (EN.Certificate.SharedKeys.v31093, maskMove16), (EN.Certificate.SharedKeys.v27490, maskMove37), (EN.Certificate.SharedKeys.v28360, maskMove38), (EN.Certificate.SharedKeys.v27845, maskMove39), (EN.Certificate.SharedKeys.v29033, maskMove40), (EN.Certificate.SharedKeys.v31405, maskMove45), (EN.Certificate.SharedKeys.v31471, maskMove46), (EN.Certificate.SharedKeys.v31767, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove48), (EN.Certificate.SharedKeys.v33117, maskMove21), (EN.Certificate.SharedKeys.v33159, maskMove22), (EN.Certificate.SharedKeys.v33225, maskMove23), (EN.Certificate.SharedKeys.v33303, maskMove24), (EN.Certificate.SharedKeys.v33582, maskMove29), (EN.Certificate.SharedKeys.v33660, maskMove30), (EN.Certificate.SharedKeys.v33738, maskMove31), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1000127) 67108864, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06392, maskMove0), (EN.Certificate.SharedKeys.v18460, maskMove95), (EN.Certificate.SharedKeys.v18733, maskMove85), (EN.Certificate.SharedKeys.v19545, maskMove91), (EN.Certificate.SharedKeys.v19757, maskMove86), (EN.Certificate.SharedKeys.v22745, maskMove94), (EN.Certificate.SharedKeys.v23001, maskMove87), (EN.Certificate.SharedKeys.v23274, maskMove92), (EN.Certificate.SharedKeys.v23365, maskMove88), (EN.Certificate.SharedKeys.v26097, maskMove9), (EN.Certificate.SharedKeys.v26310, maskMove10), (EN.Certificate.SharedKeys.v27008, maskMove11), (EN.Certificate.SharedKeys.v27111, maskMove12), (EN.Certificate.SharedKeys.v30517, maskMove13), (EN.Certificate.SharedKeys.v30583, maskMove14), (EN.Certificate.SharedKeys.v31015, maskMove15), (EN.Certificate.SharedKeys.v31093, maskMove16), (EN.Certificate.SharedKeys.v28471, maskMove41), (EN.Certificate.SharedKeys.v28581, maskMove42), (EN.Certificate.SharedKeys.v29130, maskMove43), (EN.Certificate.SharedKeys.v29262, maskMove44), (EN.Certificate.SharedKeys.v31405, maskMove45), (EN.Certificate.SharedKeys.v31471, maskMove46), (EN.Certificate.SharedKeys.v31767, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove48), (EN.Certificate.SharedKeys.v33334, maskMove25), (EN.Certificate.SharedKeys.v33372, maskMove26), (EN.Certificate.SharedKeys.v33438, maskMove27), (EN.Certificate.SharedKeys.v33516, maskMove28), (EN.Certificate.SharedKeys.v33582, maskMove29), (EN.Certificate.SharedKeys.v33660, maskMove30), (EN.Certificate.SharedKeys.v33738, maskMove31), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2269337) 67108864, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06391, maskMove0), (EN.Certificate.SharedKeys.v21811, maskMove1), (EN.Certificate.SharedKeys.v22215, maskMove2), (EN.Certificate.SharedKeys.v24230, maskMove3), (EN.Certificate.SharedKeys.v24356, maskMove4), (EN.Certificate.SharedKeys.v24776, maskMove5), (EN.Certificate.SharedKeys.v25911, maskMove6), (EN.Certificate.SharedKeys.v26640, maskMove7), (EN.Certificate.SharedKeys.v26893, maskMove8), (EN.Certificate.SharedKeys.v26097, maskMove9), (EN.Certificate.SharedKeys.v26310, maskMove10), (EN.Certificate.SharedKeys.v27008, maskMove11), (EN.Certificate.SharedKeys.v27111, maskMove12), (EN.Certificate.SharedKeys.v30517, maskMove13), (EN.Certificate.SharedKeys.v30583, maskMove14), (EN.Certificate.SharedKeys.v31015, maskMove15), (EN.Certificate.SharedKeys.v31093, maskMove16), (EN.Certificate.SharedKeys.v32134, maskMove17), (EN.Certificate.SharedKeys.v32208, maskMove18), (EN.Certificate.SharedKeys.v32640, maskMove19), (EN.Certificate.SharedKeys.v32706, maskMove20), (EN.Certificate.SharedKeys.v33117, maskMove21), (EN.Certificate.SharedKeys.v33159, maskMove22), (EN.Certificate.SharedKeys.v33225, maskMove23), (EN.Certificate.SharedKeys.v33303, maskMove24), (EN.Certificate.SharedKeys.v33334, maskMove25), (EN.Certificate.SharedKeys.v33372, maskMove26), (EN.Certificate.SharedKeys.v33438, maskMove27), (EN.Certificate.SharedKeys.v33516, maskMove28), (EN.Certificate.SharedKeys.v33582, maskMove29), (EN.Certificate.SharedKeys.v33660, maskMove30), (EN.Certificate.SharedKeys.v33738, maskMove31), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-10919103) 33554432, #[(⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06390, maskMove0), (EN.Certificate.SharedKeys.v24695, maskMove33), (EN.Certificate.SharedKeys.v25188, maskMove34), (EN.Certificate.SharedKeys.v24914, maskMove35), (EN.Certificate.SharedKeys.v25388, maskMove36), (EN.Certificate.SharedKeys.v27490, maskMove37), (EN.Certificate.SharedKeys.v28360, maskMove38), (EN.Certificate.SharedKeys.v27845, maskMove39), (EN.Certificate.SharedKeys.v29033, maskMove40), (EN.Certificate.SharedKeys.v28471, maskMove41), (EN.Certificate.SharedKeys.v28581, maskMove42), (EN.Certificate.SharedKeys.v29130, maskMove43), (EN.Certificate.SharedKeys.v29262, maskMove44), (EN.Certificate.SharedKeys.v31405, maskMove45), (EN.Certificate.SharedKeys.v31471, maskMove46), (EN.Certificate.SharedKeys.v31767, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove48), (EN.Certificate.SharedKeys.v32134, maskMove17), (EN.Certificate.SharedKeys.v32208, maskMove18), (EN.Certificate.SharedKeys.v32640, maskMove19), (EN.Certificate.SharedKeys.v32706, maskMove20), (EN.Certificate.SharedKeys.v33117, maskMove21), (EN.Certificate.SharedKeys.v33159, maskMove22), (EN.Certificate.SharedKeys.v33225, maskMove23), (EN.Certificate.SharedKeys.v33303, maskMove24), (EN.Certificate.SharedKeys.v33334, maskMove25), (EN.Certificate.SharedKeys.v33372, maskMove26), (EN.Certificate.SharedKeys.v33438, maskMove27), (EN.Certificate.SharedKeys.v33516, maskMove28), (EN.Certificate.SharedKeys.v33582, maskMove29), (EN.Certificate.SharedKeys.v33660, maskMove30), (EN.Certificate.SharedKeys.v33738, maskMove31), (EN.Certificate.SharedKeys.v33829, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-261743) 8388608, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02722, maskMove49), (EN.Certificate.SharedKeys.v06402, maskMove80), (EN.Certificate.SharedKeys.v09671, maskMove68), (EN.Certificate.SharedKeys.v07865, maskMove96), (EN.Certificate.SharedKeys.v10688, maskMove69), (EN.Certificate.SharedKeys.v12569, maskMove54), (EN.Certificate.SharedKeys.v12931, maskMove97), (EN.Certificate.SharedKeys.v12988, maskMove98), (EN.Certificate.SharedKeys.v13771, maskMove57), (EN.Certificate.SharedKeys.v10379, maskMove99), (EN.Certificate.SharedKeys.v13605, maskMove72), (EN.Certificate.SharedKeys.v11248, maskMove77), (EN.Certificate.SharedKeys.v14043, maskMove73), (EN.Certificate.SharedKeys.v14650, maskMove100), (EN.Certificate.SharedKeys.v14781, maskMove63), (EN.Certificate.SharedKeys.v14872, maskMove101), (EN.Certificate.SharedKeys.v15104, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-193593) 33554432, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02729, maskMove49), (EN.Certificate.SharedKeys.v05669, maskMove74), (EN.Certificate.SharedKeys.v07681, maskMove67), (EN.Certificate.SharedKeys.v09735, maskMove102), (EN.Certificate.SharedKeys.v10581, maskMove53), (EN.Certificate.SharedKeys.v07865, maskMove96), (EN.Certificate.SharedKeys.v10688, maskMove69), (EN.Certificate.SharedKeys.v12988, maskMove98), (EN.Certificate.SharedKeys.v13771, maskMove57), (EN.Certificate.SharedKeys.v09985, maskMove76), (EN.Certificate.SharedKeys.v13056, maskMove103), (EN.Certificate.SharedKeys.v13520, maskMove60), (EN.Certificate.SharedKeys.v13896, maskMove61), (EN.Certificate.SharedKeys.v11248, maskMove77), (EN.Certificate.SharedKeys.v14043, maskMove73), (EN.Certificate.SharedKeys.v14872, maskMove101), (EN.Certificate.SharedKeys.v15104, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-349891) 16777216, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02734, maskMove49), (EN.Certificate.SharedKeys.v05584, maskMove66), (EN.Certificate.SharedKeys.v07681, maskMove67), (EN.Certificate.SharedKeys.v07750, maskMove104), (EN.Certificate.SharedKeys.v10581, maskMove53), (EN.Certificate.SharedKeys.v09671, maskMove68), (EN.Certificate.SharedKeys.v10688, maskMove69), (EN.Certificate.SharedKeys.v12931, maskMove97), (EN.Certificate.SharedKeys.v13771, maskMove57), (EN.Certificate.SharedKeys.v09801, maskMove70), (EN.Certificate.SharedKeys.v13056, maskMove103), (EN.Certificate.SharedKeys.v11077, maskMove59), (EN.Certificate.SharedKeys.v13896, maskMove61), (EN.Certificate.SharedKeys.v13605, maskMove72), (EN.Certificate.SharedKeys.v14043, maskMove73), (EN.Certificate.SharedKeys.v14781, maskMove63), (EN.Certificate.SharedKeys.v15104, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove154 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove155 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove156 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove157 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove158 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove159 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove160 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove161 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove162 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove163 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove164 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove165 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove169 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove170 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove171 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove172 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove173 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove174 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove175 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove176 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove177 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-516815) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02721, maskMove0), (EN.Certificate.SharedKeys.v08229, maskMove1), (EN.Certificate.SharedKeys.v09801, maskMove2), (EN.Certificate.SharedKeys.v09985, maskMove3), (EN.Certificate.SharedKeys.v13056, maskMove4), (EN.Certificate.SharedKeys.v10355, maskMove5), (EN.Certificate.SharedKeys.v11077, maskMove6), (EN.Certificate.SharedKeys.v13520, maskMove7), (EN.Certificate.SharedKeys.v13896, maskMove8), (EN.Certificate.SharedKeys.v10379, maskMove9), (EN.Certificate.SharedKeys.v13605, maskMove10), (EN.Certificate.SharedKeys.v11248, maskMove11), (EN.Certificate.SharedKeys.v14043, maskMove12), (EN.Certificate.SharedKeys.v14650, maskMove13), (EN.Certificate.SharedKeys.v14781, maskMove14), (EN.Certificate.SharedKeys.v14872, maskMove15), (EN.Certificate.SharedKeys.v15104, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2642385) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02725, maskMove0), (EN.Certificate.SharedKeys.v06363, maskMove17), (EN.Certificate.SharedKeys.v07750, maskMove18), (EN.Certificate.SharedKeys.v09735, maskMove19), (EN.Certificate.SharedKeys.v10581, maskMove20), (EN.Certificate.SharedKeys.v12569, maskMove21), (EN.Certificate.SharedKeys.v12931, maskMove22), (EN.Certificate.SharedKeys.v12988, maskMove23), (EN.Certificate.SharedKeys.v13771, maskMove24), (EN.Certificate.SharedKeys.v10355, maskMove5), (EN.Certificate.SharedKeys.v11077, maskMove6), (EN.Certificate.SharedKeys.v13520, maskMove7), (EN.Certificate.SharedKeys.v13896, maskMove8), (EN.Certificate.SharedKeys.v14650, maskMove13), (EN.Certificate.SharedKeys.v14781, maskMove14), (EN.Certificate.SharedKeys.v14872, maskMove15), (EN.Certificate.SharedKeys.v15104, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-153955) 8388608, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06402, maskMove25), (EN.Certificate.SharedKeys.v16578, maskMove26), (EN.Certificate.SharedKeys.v17351, maskMove27), (EN.Certificate.SharedKeys.v18668, maskMove28), (EN.Certificate.SharedKeys.v19659, maskMove29), (EN.Certificate.SharedKeys.v18730, maskMove30), (EN.Certificate.SharedKeys.v19758, maskMove31), (EN.Certificate.SharedKeys.v23004, maskMove32), (EN.Certificate.SharedKeys.v23368, maskMove33), (EN.Certificate.SharedKeys.v22225, maskMove34), (EN.Certificate.SharedKeys.v24361, maskMove35), (EN.Certificate.SharedKeys.v25910, maskMove36), (EN.Certificate.SharedKeys.v26902, maskMove37), (EN.Certificate.SharedKeys.v26312, maskMove38), (EN.Certificate.SharedKeys.v27117, maskMove39), (EN.Certificate.SharedKeys.v30584, maskMove40), (EN.Certificate.SharedKeys.v31094, maskMove41), (EN.Certificate.SharedKeys.v25191, maskMove42), (EN.Certificate.SharedKeys.v25390, maskMove43), (EN.Certificate.SharedKeys.v28366, maskMove44), (EN.Certificate.SharedKeys.v29037, maskMove45), (EN.Certificate.SharedKeys.v28587, maskMove46), (EN.Certificate.SharedKeys.v29268, maskMove47), (EN.Certificate.SharedKeys.v31472, maskMove48), (EN.Certificate.SharedKeys.v31846, maskMove49), (EN.Certificate.SharedKeys.v32209, maskMove50), (EN.Certificate.SharedKeys.v32707, maskMove51), (EN.Certificate.SharedKeys.v33160, maskMove52), (EN.Certificate.SharedKeys.v33304, maskMove53), (EN.Certificate.SharedKeys.v33373, maskMove54), (EN.Certificate.SharedKeys.v33517, maskMove55), (EN.Certificate.SharedKeys.v33661, maskMove56), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1016661) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06401, maskMove25), (EN.Certificate.SharedKeys.v16968, maskMove58), (EN.Certificate.SharedKeys.v17351, maskMove27), (EN.Certificate.SharedKeys.v19464, maskMove59), (EN.Certificate.SharedKeys.v19659, maskMove29), (EN.Certificate.SharedKeys.v19547, maskMove60), (EN.Certificate.SharedKeys.v19758, maskMove31), (EN.Certificate.SharedKeys.v23276, maskMove61), (EN.Certificate.SharedKeys.v23368, maskMove33), (EN.Certificate.SharedKeys.v24235, maskMove62), (EN.Certificate.SharedKeys.v24361, maskMove35), (EN.Certificate.SharedKeys.v26649, maskMove63), (EN.Certificate.SharedKeys.v26902, maskMove37), (EN.Certificate.SharedKeys.v27012, maskMove64), (EN.Certificate.SharedKeys.v27117, maskMove39), (EN.Certificate.SharedKeys.v31016, maskMove65), (EN.Certificate.SharedKeys.v31094, maskMove41), (EN.Certificate.SharedKeys.v24928, maskMove66), (EN.Certificate.SharedKeys.v25390, maskMove43), (EN.Certificate.SharedKeys.v27865, maskMove67), (EN.Certificate.SharedKeys.v29037, maskMove45), (EN.Certificate.SharedKeys.v29136, maskMove68), (EN.Certificate.SharedKeys.v29268, maskMove47), (EN.Certificate.SharedKeys.v31768, maskMove69), (EN.Certificate.SharedKeys.v31846, maskMove49), (EN.Certificate.SharedKeys.v32641, maskMove70), (EN.Certificate.SharedKeys.v32707, maskMove51), (EN.Certificate.SharedKeys.v33226, maskMove71), (EN.Certificate.SharedKeys.v33304, maskMove53), (EN.Certificate.SharedKeys.v33439, maskMove72), (EN.Certificate.SharedKeys.v33517, maskMove55), (EN.Certificate.SharedKeys.v33739, maskMove73), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (726693) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06400, maskMove25), (EN.Certificate.SharedKeys.v18034, maskMove74), (EN.Certificate.SharedKeys.v18668, maskMove28), (EN.Certificate.SharedKeys.v19464, maskMove59), (EN.Certificate.SharedKeys.v19659, maskMove29), (EN.Certificate.SharedKeys.v22748, maskMove75), (EN.Certificate.SharedKeys.v23004, maskMove32), (EN.Certificate.SharedKeys.v23276, maskMove61), (EN.Certificate.SharedKeys.v23368, maskMove33), (EN.Certificate.SharedKeys.v24773, maskMove76), (EN.Certificate.SharedKeys.v25910, maskMove36), (EN.Certificate.SharedKeys.v26649, maskMove63), (EN.Certificate.SharedKeys.v26902, maskMove37), (EN.Certificate.SharedKeys.v30518, maskMove77), (EN.Certificate.SharedKeys.v30584, maskMove40), (EN.Certificate.SharedKeys.v31016, maskMove65), (EN.Certificate.SharedKeys.v31094, maskMove41), (EN.Certificate.SharedKeys.v27489, maskMove78), (EN.Certificate.SharedKeys.v28366, maskMove44), (EN.Certificate.SharedKeys.v27865, maskMove67), (EN.Certificate.SharedKeys.v29037, maskMove45), (EN.Certificate.SharedKeys.v31406, maskMove79), (EN.Certificate.SharedKeys.v31472, maskMove48), (EN.Certificate.SharedKeys.v31768, maskMove69), (EN.Certificate.SharedKeys.v31846, maskMove49), (EN.Certificate.SharedKeys.v33118, maskMove80), (EN.Certificate.SharedKeys.v33160, maskMove52), (EN.Certificate.SharedKeys.v33226, maskMove71), (EN.Certificate.SharedKeys.v33304, maskMove53), (EN.Certificate.SharedKeys.v33583, maskMove81), (EN.Certificate.SharedKeys.v33661, maskMove56), (EN.Certificate.SharedKeys.v33739, maskMove73), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-456227) 33554432, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06399, maskMove25), (EN.Certificate.SharedKeys.v18457, maskMove82), (EN.Certificate.SharedKeys.v18730, maskMove30), (EN.Certificate.SharedKeys.v19547, maskMove60), (EN.Certificate.SharedKeys.v19758, maskMove31), (EN.Certificate.SharedKeys.v22748, maskMove75), (EN.Certificate.SharedKeys.v23004, maskMove32), (EN.Certificate.SharedKeys.v23276, maskMove61), (EN.Certificate.SharedKeys.v23368, maskMove33), (EN.Certificate.SharedKeys.v26096, maskMove83), (EN.Certificate.SharedKeys.v26312, maskMove38), (EN.Certificate.SharedKeys.v27012, maskMove64), (EN.Certificate.SharedKeys.v27117, maskMove39), (EN.Certificate.SharedKeys.v30518, maskMove77), (EN.Certificate.SharedKeys.v30584, maskMove40), (EN.Certificate.SharedKeys.v31016, maskMove65), (EN.Certificate.SharedKeys.v31094, maskMove41), (EN.Certificate.SharedKeys.v28477, maskMove84), (EN.Certificate.SharedKeys.v28587, maskMove46), (EN.Certificate.SharedKeys.v29136, maskMove68), (EN.Certificate.SharedKeys.v29268, maskMove47), (EN.Certificate.SharedKeys.v31406, maskMove79), (EN.Certificate.SharedKeys.v31472, maskMove48), (EN.Certificate.SharedKeys.v31768, maskMove69), (EN.Certificate.SharedKeys.v31846, maskMove49), (EN.Certificate.SharedKeys.v33335, maskMove85), (EN.Certificate.SharedKeys.v33373, maskMove54), (EN.Certificate.SharedKeys.v33439, maskMove72), (EN.Certificate.SharedKeys.v33517, maskMove55), (EN.Certificate.SharedKeys.v33583, maskMove81), (EN.Certificate.SharedKeys.v33661, maskMove56), (EN.Certificate.SharedKeys.v33739, maskMove73), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2903397) 67108864, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06398, maskMove25), (EN.Certificate.SharedKeys.v21820, maskMove86), (EN.Certificate.SharedKeys.v22225, maskMove34), (EN.Certificate.SharedKeys.v24235, maskMove62), (EN.Certificate.SharedKeys.v24361, maskMove35), (EN.Certificate.SharedKeys.v24773, maskMove76), (EN.Certificate.SharedKeys.v25910, maskMove36), (EN.Certificate.SharedKeys.v26649, maskMove63), (EN.Certificate.SharedKeys.v26902, maskMove37), (EN.Certificate.SharedKeys.v26096, maskMove83), (EN.Certificate.SharedKeys.v26312, maskMove38), (EN.Certificate.SharedKeys.v27012, maskMove64), (EN.Certificate.SharedKeys.v27117, maskMove39), (EN.Certificate.SharedKeys.v30518, maskMove77), (EN.Certificate.SharedKeys.v30584, maskMove40), (EN.Certificate.SharedKeys.v31016, maskMove65), (EN.Certificate.SharedKeys.v31094, maskMove41), (EN.Certificate.SharedKeys.v32153, maskMove87), (EN.Certificate.SharedKeys.v32209, maskMove50), (EN.Certificate.SharedKeys.v32641, maskMove70), (EN.Certificate.SharedKeys.v32707, maskMove51), (EN.Certificate.SharedKeys.v33118, maskMove80), (EN.Certificate.SharedKeys.v33160, maskMove52), (EN.Certificate.SharedKeys.v33226, maskMove71), (EN.Certificate.SharedKeys.v33304, maskMove53), (EN.Certificate.SharedKeys.v33335, maskMove85), (EN.Certificate.SharedKeys.v33373, maskMove54), (EN.Certificate.SharedKeys.v33439, maskMove72), (EN.Certificate.SharedKeys.v33517, maskMove55), (EN.Certificate.SharedKeys.v33583, maskMove81), (EN.Certificate.SharedKeys.v33661, maskMove56), (EN.Certificate.SharedKeys.v33739, maskMove73), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (193245) 16777216, #[(⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06397, maskMove25), (EN.Certificate.SharedKeys.v24710, maskMove88), (EN.Certificate.SharedKeys.v25191, maskMove42), (EN.Certificate.SharedKeys.v24928, maskMove66), (EN.Certificate.SharedKeys.v25390, maskMove43), (EN.Certificate.SharedKeys.v27489, maskMove78), (EN.Certificate.SharedKeys.v28366, maskMove44), (EN.Certificate.SharedKeys.v27865, maskMove67), (EN.Certificate.SharedKeys.v29037, maskMove45), (EN.Certificate.SharedKeys.v28477, maskMove84), (EN.Certificate.SharedKeys.v28587, maskMove46), (EN.Certificate.SharedKeys.v29136, maskMove68), (EN.Certificate.SharedKeys.v29268, maskMove47), (EN.Certificate.SharedKeys.v31406, maskMove79), (EN.Certificate.SharedKeys.v31472, maskMove48), (EN.Certificate.SharedKeys.v31768, maskMove69), (EN.Certificate.SharedKeys.v31846, maskMove49), (EN.Certificate.SharedKeys.v32153, maskMove87), (EN.Certificate.SharedKeys.v32209, maskMove50), (EN.Certificate.SharedKeys.v32641, maskMove70), (EN.Certificate.SharedKeys.v32707, maskMove51), (EN.Certificate.SharedKeys.v33118, maskMove80), (EN.Certificate.SharedKeys.v33160, maskMove52), (EN.Certificate.SharedKeys.v33226, maskMove71), (EN.Certificate.SharedKeys.v33304, maskMove53), (EN.Certificate.SharedKeys.v33335, maskMove85), (EN.Certificate.SharedKeys.v33373, maskMove54), (EN.Certificate.SharedKeys.v33439, maskMove72), (EN.Certificate.SharedKeys.v33517, maskMove55), (EN.Certificate.SharedKeys.v33583, maskMove81), (EN.Certificate.SharedKeys.v33661, maskMove56), (EN.Certificate.SharedKeys.v33739, maskMove73), (EN.Certificate.SharedKeys.v33830, maskMove57)]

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
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-305637) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02799, maskMove89), (EN.Certificate.SharedKeys.v06409, maskMove90), (EN.Certificate.SharedKeys.v07871, maskMove91), (EN.Certificate.SharedKeys.v10220, maskMove92), (EN.Certificate.SharedKeys.v10731, maskMove93), (EN.Certificate.SharedKeys.v10417, maskMove94), (EN.Certificate.SharedKeys.v11260, maskMove95), (EN.Certificate.SharedKeys.v13627, maskMove96), (EN.Certificate.SharedKeys.v14055, maskMove97), (EN.Certificate.SharedKeys.v12649, maskMove98), (EN.Certificate.SharedKeys.v13192, maskMove99), (EN.Certificate.SharedKeys.v13665, maskMove100), (EN.Certificate.SharedKeys.v14106, maskMove101), (EN.Certificate.SharedKeys.v14687, maskMove102), (EN.Certificate.SharedKeys.v14885, maskMove103), (EN.Certificate.SharedKeys.v15130, maskMove104), (EN.Certificate.SharedKeys.v15292, maskMove105)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-115389) 16777216, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02804, maskMove89), (EN.Certificate.SharedKeys.v05691, maskMove106), (EN.Certificate.SharedKeys.v07871, maskMove91), (EN.Certificate.SharedKeys.v07914, maskMove107), (EN.Certificate.SharedKeys.v10731, maskMove93), (EN.Certificate.SharedKeys.v10056, maskMove108), (EN.Certificate.SharedKeys.v11260, maskMove95), (EN.Certificate.SharedKeys.v13143, maskMove109), (EN.Certificate.SharedKeys.v14055, maskMove97), (EN.Certificate.SharedKeys.v10114, maskMove110), (EN.Certificate.SharedKeys.v13192, maskMove99), (EN.Certificate.SharedKeys.v11343, maskMove111), (EN.Certificate.SharedKeys.v14106, maskMove101), (EN.Certificate.SharedKeys.v14603, maskMove112), (EN.Certificate.SharedKeys.v14885, maskMove103), (EN.Certificate.SharedKeys.v14958, maskMove113), (EN.Certificate.SharedKeys.v15292, maskMove105)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-269489) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02798, maskMove89), (EN.Certificate.SharedKeys.v06589, maskMove114), (EN.Certificate.SharedKeys.v07914, maskMove107), (EN.Certificate.SharedKeys.v10220, maskMove92), (EN.Certificate.SharedKeys.v10731, maskMove93), (EN.Certificate.SharedKeys.v12591, maskMove115), (EN.Certificate.SharedKeys.v13143, maskMove109), (EN.Certificate.SharedKeys.v13627, maskMove96), (EN.Certificate.SharedKeys.v14055, maskMove97), (EN.Certificate.SharedKeys.v10659, maskMove116), (EN.Certificate.SharedKeys.v11343, maskMove111), (EN.Certificate.SharedKeys.v13665, maskMove100), (EN.Certificate.SharedKeys.v14106, maskMove101), (EN.Certificate.SharedKeys.v14782, maskMove117), (EN.Certificate.SharedKeys.v14958, maskMove113), (EN.Certificate.SharedKeys.v15130, maskMove104), (EN.Certificate.SharedKeys.v15292, maskMove105)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-534621) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02797, maskMove89), (EN.Certificate.SharedKeys.v08807, maskMove118), (EN.Certificate.SharedKeys.v10056, maskMove108), (EN.Certificate.SharedKeys.v10417, maskMove94), (EN.Certificate.SharedKeys.v11260, maskMove95), (EN.Certificate.SharedKeys.v12591, maskMove115), (EN.Certificate.SharedKeys.v13143, maskMove109), (EN.Certificate.SharedKeys.v13627, maskMove96), (EN.Certificate.SharedKeys.v14055, maskMove97), (EN.Certificate.SharedKeys.v13602, maskMove119), (EN.Certificate.SharedKeys.v14603, maskMove112), (EN.Certificate.SharedKeys.v14687, maskMove102), (EN.Certificate.SharedKeys.v14885, maskMove103), (EN.Certificate.SharedKeys.v14782, maskMove117), (EN.Certificate.SharedKeys.v14958, maskMove113), (EN.Certificate.SharedKeys.v15130, maskMove104), (EN.Certificate.SharedKeys.v15292, maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-254103) 67108864, #[(⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02796, maskMove89), (EN.Certificate.SharedKeys.v08841, maskMove120), (EN.Certificate.SharedKeys.v10114, maskMove110), (EN.Certificate.SharedKeys.v12649, maskMove98), (EN.Certificate.SharedKeys.v13192, maskMove99), (EN.Certificate.SharedKeys.v10659, maskMove116), (EN.Certificate.SharedKeys.v11343, maskMove111), (EN.Certificate.SharedKeys.v13665, maskMove100), (EN.Certificate.SharedKeys.v14106, maskMove101), (EN.Certificate.SharedKeys.v13602, maskMove119), (EN.Certificate.SharedKeys.v14603, maskMove112), (EN.Certificate.SharedKeys.v14687, maskMove102), (EN.Certificate.SharedKeys.v14885, maskMove103), (EN.Certificate.SharedKeys.v14782, maskMove117), (EN.Certificate.SharedKeys.v14958, maskMove113), (EN.Certificate.SharedKeys.v15130, maskMove104), (EN.Certificate.SharedKeys.v15292, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (135779) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06409, maskMove121), (EN.Certificate.SharedKeys.v16579, maskMove122), (EN.Certificate.SharedKeys.v17352, maskMove123), (EN.Certificate.SharedKeys.v18678, maskMove124), (EN.Certificate.SharedKeys.v19660, maskMove125), (EN.Certificate.SharedKeys.v18736, maskMove126), (EN.Certificate.SharedKeys.v19760, maskMove127), (EN.Certificate.SharedKeys.v23010, maskMove128), (EN.Certificate.SharedKeys.v23370, maskMove129), (EN.Certificate.SharedKeys.v22281, maskMove130), (EN.Certificate.SharedKeys.v24364, maskMove131), (EN.Certificate.SharedKeys.v25920, maskMove132), (EN.Certificate.SharedKeys.v26905, maskMove133), (EN.Certificate.SharedKeys.v26316, maskMove134), (EN.Certificate.SharedKeys.v27118, maskMove135), (EN.Certificate.SharedKeys.v30585, maskMove136), (EN.Certificate.SharedKeys.v31095, maskMove137), (EN.Certificate.SharedKeys.v25192, maskMove138), (EN.Certificate.SharedKeys.v25392, maskMove139), (EN.Certificate.SharedKeys.v28367, maskMove140), (EN.Certificate.SharedKeys.v29039, maskMove141), (EN.Certificate.SharedKeys.v28588, maskMove142), (EN.Certificate.SharedKeys.v29269, maskMove143), (EN.Certificate.SharedKeys.v31473, maskMove144), (EN.Certificate.SharedKeys.v31847, maskMove145), (EN.Certificate.SharedKeys.v32276, maskMove146), (EN.Certificate.SharedKeys.v32786, maskMove147), (EN.Certificate.SharedKeys.v33239, maskMove148), (EN.Certificate.SharedKeys.v33886, maskMove149), (EN.Certificate.SharedKeys.v33452, maskMove150), (EN.Certificate.SharedKeys.v33983, maskMove151), (EN.Certificate.SharedKeys.v34159, maskMove152), (EN.Certificate.SharedKeys.v34355, maskMove153)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (45849) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06408, maskMove121), (EN.Certificate.SharedKeys.v16969, maskMove154), (EN.Certificate.SharedKeys.v17352, maskMove123), (EN.Certificate.SharedKeys.v19466, maskMove155), (EN.Certificate.SharedKeys.v19660, maskMove125), (EN.Certificate.SharedKeys.v19550, maskMove156), (EN.Certificate.SharedKeys.v19760, maskMove127), (EN.Certificate.SharedKeys.v23280, maskMove157), (EN.Certificate.SharedKeys.v23370, maskMove129), (EN.Certificate.SharedKeys.v24237, maskMove158), (EN.Certificate.SharedKeys.v24364, maskMove131), (EN.Certificate.SharedKeys.v26652, maskMove159), (EN.Certificate.SharedKeys.v26905, maskMove133), (EN.Certificate.SharedKeys.v27014, maskMove160), (EN.Certificate.SharedKeys.v27118, maskMove135), (EN.Certificate.SharedKeys.v31017, maskMove161), (EN.Certificate.SharedKeys.v31095, maskMove137), (EN.Certificate.SharedKeys.v24931, maskMove162), (EN.Certificate.SharedKeys.v25392, maskMove139), (EN.Certificate.SharedKeys.v27868, maskMove163), (EN.Certificate.SharedKeys.v29039, maskMove141), (EN.Certificate.SharedKeys.v29137, maskMove164), (EN.Certificate.SharedKeys.v29269, maskMove143), (EN.Certificate.SharedKeys.v31769, maskMove165), (EN.Certificate.SharedKeys.v31847, maskMove145), (EN.Certificate.SharedKeys.v32708, maskMove166), (EN.Certificate.SharedKeys.v32786, maskMove147), (EN.Certificate.SharedKeys.v33831, maskMove167), (EN.Certificate.SharedKeys.v33886, maskMove149), (EN.Certificate.SharedKeys.v33932, maskMove168), (EN.Certificate.SharedKeys.v33983, maskMove151), (EN.Certificate.SharedKeys.v34250, maskMove169), (EN.Certificate.SharedKeys.v34355, maskMove153)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-32539) 8388608, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06407, maskMove121), (EN.Certificate.SharedKeys.v18411, maskMove170), (EN.Certificate.SharedKeys.v18678, maskMove124), (EN.Certificate.SharedKeys.v19466, maskMove155), (EN.Certificate.SharedKeys.v19660, maskMove125), (EN.Certificate.SharedKeys.v22754, maskMove171), (EN.Certificate.SharedKeys.v23010, maskMove128), (EN.Certificate.SharedKeys.v23280, maskMove157), (EN.Certificate.SharedKeys.v23370, maskMove129), (EN.Certificate.SharedKeys.v25793, maskMove172), (EN.Certificate.SharedKeys.v25920, maskMove132), (EN.Certificate.SharedKeys.v26652, maskMove159), (EN.Certificate.SharedKeys.v26905, maskMove133), (EN.Certificate.SharedKeys.v30519, maskMove173), (EN.Certificate.SharedKeys.v30585, maskMove136), (EN.Certificate.SharedKeys.v31017, maskMove161), (EN.Certificate.SharedKeys.v31095, maskMove137), (EN.Certificate.SharedKeys.v27726, maskMove174), (EN.Certificate.SharedKeys.v28367, maskMove140), (EN.Certificate.SharedKeys.v27868, maskMove163), (EN.Certificate.SharedKeys.v29039, maskMove141), (EN.Certificate.SharedKeys.v31407, maskMove175), (EN.Certificate.SharedKeys.v31473, maskMove144), (EN.Certificate.SharedKeys.v31769, maskMove165), (EN.Certificate.SharedKeys.v31847, maskMove145), (EN.Certificate.SharedKeys.v33161, maskMove176), (EN.Certificate.SharedKeys.v33239, maskMove148), (EN.Certificate.SharedKeys.v33831, maskMove167), (EN.Certificate.SharedKeys.v33886, maskMove149), (EN.Certificate.SharedKeys.v34068, maskMove177), (EN.Certificate.SharedKeys.v34159, maskMove152), (EN.Certificate.SharedKeys.v34250, maskMove169), (EN.Certificate.SharedKeys.v34355, maskMove153)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-267413) 33554432, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06406, maskMove0), (EN.Certificate.SharedKeys.v18512, maskMove1), (EN.Certificate.SharedKeys.v18736, maskMove2), (EN.Certificate.SharedKeys.v19550, maskMove3), (EN.Certificate.SharedKeys.v19760, maskMove4), (EN.Certificate.SharedKeys.v22754, maskMove5), (EN.Certificate.SharedKeys.v23010, maskMove6), (EN.Certificate.SharedKeys.v23280, maskMove7), (EN.Certificate.SharedKeys.v23370, maskMove8), (EN.Certificate.SharedKeys.v26161, maskMove9), (EN.Certificate.SharedKeys.v26316, maskMove10), (EN.Certificate.SharedKeys.v27014, maskMove11), (EN.Certificate.SharedKeys.v27118, maskMove12), (EN.Certificate.SharedKeys.v30519, maskMove13), (EN.Certificate.SharedKeys.v30585, maskMove14), (EN.Certificate.SharedKeys.v31017, maskMove15), (EN.Certificate.SharedKeys.v31095, maskMove16), (EN.Certificate.SharedKeys.v28478, maskMove17), (EN.Certificate.SharedKeys.v28588, maskMove18), (EN.Certificate.SharedKeys.v29137, maskMove19), (EN.Certificate.SharedKeys.v29269, maskMove20), (EN.Certificate.SharedKeys.v31407, maskMove21), (EN.Certificate.SharedKeys.v31473, maskMove22), (EN.Certificate.SharedKeys.v31769, maskMove23), (EN.Certificate.SharedKeys.v31847, maskMove24), (EN.Certificate.SharedKeys.v33374, maskMove25), (EN.Certificate.SharedKeys.v33452, maskMove26), (EN.Certificate.SharedKeys.v33932, maskMove27), (EN.Certificate.SharedKeys.v33983, maskMove28), (EN.Certificate.SharedKeys.v34068, maskMove29), (EN.Certificate.SharedKeys.v34159, maskMove30), (EN.Certificate.SharedKeys.v34250, maskMove31), (EN.Certificate.SharedKeys.v34355, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-163499) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06405, maskMove0), (EN.Certificate.SharedKeys.v21867, maskMove33), (EN.Certificate.SharedKeys.v22281, maskMove34), (EN.Certificate.SharedKeys.v24237, maskMove35), (EN.Certificate.SharedKeys.v24364, maskMove36), (EN.Certificate.SharedKeys.v25793, maskMove37), (EN.Certificate.SharedKeys.v25920, maskMove38), (EN.Certificate.SharedKeys.v26652, maskMove39), (EN.Certificate.SharedKeys.v26905, maskMove40), (EN.Certificate.SharedKeys.v26161, maskMove9), (EN.Certificate.SharedKeys.v26316, maskMove10), (EN.Certificate.SharedKeys.v27014, maskMove11), (EN.Certificate.SharedKeys.v27118, maskMove12), (EN.Certificate.SharedKeys.v30519, maskMove13), (EN.Certificate.SharedKeys.v30585, maskMove14), (EN.Certificate.SharedKeys.v31017, maskMove15), (EN.Certificate.SharedKeys.v31095, maskMove16), (EN.Certificate.SharedKeys.v32210, maskMove41), (EN.Certificate.SharedKeys.v32276, maskMove42), (EN.Certificate.SharedKeys.v32708, maskMove43), (EN.Certificate.SharedKeys.v32786, maskMove44), (EN.Certificate.SharedKeys.v33161, maskMove45), (EN.Certificate.SharedKeys.v33239, maskMove46), (EN.Certificate.SharedKeys.v33831, maskMove47), (EN.Certificate.SharedKeys.v33886, maskMove48), (EN.Certificate.SharedKeys.v33374, maskMove25), (EN.Certificate.SharedKeys.v33452, maskMove26), (EN.Certificate.SharedKeys.v33932, maskMove27), (EN.Certificate.SharedKeys.v33983, maskMove28), (EN.Certificate.SharedKeys.v34068, maskMove29), (EN.Certificate.SharedKeys.v34159, maskMove30), (EN.Certificate.SharedKeys.v34250, maskMove31), (EN.Certificate.SharedKeys.v34355, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-824725) 67108864, #[(⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06404, maskMove0), (EN.Certificate.SharedKeys.v24711, maskMove49), (EN.Certificate.SharedKeys.v25192, maskMove50), (EN.Certificate.SharedKeys.v24931, maskMove51), (EN.Certificate.SharedKeys.v25392, maskMove52), (EN.Certificate.SharedKeys.v27726, maskMove53), (EN.Certificate.SharedKeys.v28367, maskMove54), (EN.Certificate.SharedKeys.v27868, maskMove55), (EN.Certificate.SharedKeys.v29039, maskMove56), (EN.Certificate.SharedKeys.v28478, maskMove17), (EN.Certificate.SharedKeys.v28588, maskMove18), (EN.Certificate.SharedKeys.v29137, maskMove19), (EN.Certificate.SharedKeys.v29269, maskMove20), (EN.Certificate.SharedKeys.v31407, maskMove21), (EN.Certificate.SharedKeys.v31473, maskMove22), (EN.Certificate.SharedKeys.v31769, maskMove23), (EN.Certificate.SharedKeys.v31847, maskMove24), (EN.Certificate.SharedKeys.v32210, maskMove41), (EN.Certificate.SharedKeys.v32276, maskMove42), (EN.Certificate.SharedKeys.v32708, maskMove43), (EN.Certificate.SharedKeys.v32786, maskMove44), (EN.Certificate.SharedKeys.v33161, maskMove45), (EN.Certificate.SharedKeys.v33239, maskMove46), (EN.Certificate.SharedKeys.v33831, maskMove47), (EN.Certificate.SharedKeys.v33886, maskMove48), (EN.Certificate.SharedKeys.v33374, maskMove25), (EN.Certificate.SharedKeys.v33452, maskMove26), (EN.Certificate.SharedKeys.v33932, maskMove27), (EN.Certificate.SharedKeys.v33983, maskMove28), (EN.Certificate.SharedKeys.v34068, maskMove29), (EN.Certificate.SharedKeys.v34159, maskMove30), (EN.Certificate.SharedKeys.v34250, maskMove31), (EN.Certificate.SharedKeys.v34355, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-452905) 16777216, #[(⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02875, maskMove57), (EN.Certificate.SharedKeys.v06416, maskMove58), (EN.Certificate.SharedKeys.v07896, maskMove59), (EN.Certificate.SharedKeys.v10225, maskMove60), (EN.Certificate.SharedKeys.v10764, maskMove61), (EN.Certificate.SharedKeys.v10424, maskMove62), (EN.Certificate.SharedKeys.v11286, maskMove63), (EN.Certificate.SharedKeys.v13634, maskMove64), (EN.Certificate.SharedKeys.v14081, maskMove65), (EN.Certificate.SharedKeys.v12656, maskMove66), (EN.Certificate.SharedKeys.v13211, maskMove67), (EN.Certificate.SharedKeys.v13685, maskMove68), (EN.Certificate.SharedKeys.v14133, maskMove69), (EN.Certificate.SharedKeys.v14708, maskMove70), (EN.Certificate.SharedKeys.v14925, maskMove71), (EN.Certificate.SharedKeys.v15180, maskMove72), (EN.Certificate.SharedKeys.v15342, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-67727) 67108864, #[(⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02880, maskMove57), (EN.Certificate.SharedKeys.v05724, maskMove74), (EN.Certificate.SharedKeys.v07896, maskMove59), (EN.Certificate.SharedKeys.v07933, maskMove75), (EN.Certificate.SharedKeys.v10764, maskMove61), (EN.Certificate.SharedKeys.v10089, maskMove76), (EN.Certificate.SharedKeys.v11286, maskMove63), (EN.Certificate.SharedKeys.v13168, maskMove77), (EN.Certificate.SharedKeys.v14081, maskMove65), (EN.Certificate.SharedKeys.v10127, maskMove78), (EN.Certificate.SharedKeys.v13211, maskMove67), (EN.Certificate.SharedKeys.v11363, maskMove79), (EN.Certificate.SharedKeys.v14133, maskMove69), (EN.Certificate.SharedKeys.v14620, maskMove80), (EN.Certificate.SharedKeys.v14925, maskMove71), (EN.Certificate.SharedKeys.v14998, maskMove81), (EN.Certificate.SharedKeys.v15342, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-874535) 67108864, #[(⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02874, maskMove57), (EN.Certificate.SharedKeys.v06484, maskMove82), (EN.Certificate.SharedKeys.v07933, maskMove75), (EN.Certificate.SharedKeys.v10225, maskMove60), (EN.Certificate.SharedKeys.v10764, maskMove61), (EN.Certificate.SharedKeys.v12619, maskMove83), (EN.Certificate.SharedKeys.v13168, maskMove77), (EN.Certificate.SharedKeys.v13634, maskMove64), (EN.Certificate.SharedKeys.v14081, maskMove65), (EN.Certificate.SharedKeys.v10505, maskMove84), (EN.Certificate.SharedKeys.v11363, maskMove79), (EN.Certificate.SharedKeys.v13685, maskMove68), (EN.Certificate.SharedKeys.v14133, maskMove69), (EN.Certificate.SharedKeys.v14796, maskMove85), (EN.Certificate.SharedKeys.v14998, maskMove81), (EN.Certificate.SharedKeys.v15180, maskMove72), (EN.Certificate.SharedKeys.v15342, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-488415) 67108864, #[(⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02873, maskMove57), (EN.Certificate.SharedKeys.v08828, maskMove86), (EN.Certificate.SharedKeys.v10089, maskMove76), (EN.Certificate.SharedKeys.v10424, maskMove62), (EN.Certificate.SharedKeys.v11286, maskMove63), (EN.Certificate.SharedKeys.v12619, maskMove83), (EN.Certificate.SharedKeys.v13168, maskMove77), (EN.Certificate.SharedKeys.v13634, maskMove64), (EN.Certificate.SharedKeys.v14081, maskMove65), (EN.Certificate.SharedKeys.v13614, maskMove87), (EN.Certificate.SharedKeys.v14620, maskMove80), (EN.Certificate.SharedKeys.v14708, maskMove70), (EN.Certificate.SharedKeys.v14925, maskMove71), (EN.Certificate.SharedKeys.v14796, maskMove85), (EN.Certificate.SharedKeys.v14998, maskMove81), (EN.Certificate.SharedKeys.v15180, maskMove72), (EN.Certificate.SharedKeys.v15342, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-44053) 8388608, #[(⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02872, maskMove57), (EN.Certificate.SharedKeys.v08855, maskMove88), (EN.Certificate.SharedKeys.v10127, maskMove78), (EN.Certificate.SharedKeys.v12656, maskMove66), (EN.Certificate.SharedKeys.v13211, maskMove67), (EN.Certificate.SharedKeys.v10505, maskMove84), (EN.Certificate.SharedKeys.v11363, maskMove79), (EN.Certificate.SharedKeys.v13685, maskMove68), (EN.Certificate.SharedKeys.v14133, maskMove69), (EN.Certificate.SharedKeys.v13614, maskMove87), (EN.Certificate.SharedKeys.v14620, maskMove80), (EN.Certificate.SharedKeys.v14708, maskMove70), (EN.Certificate.SharedKeys.v14925, maskMove71), (EN.Certificate.SharedKeys.v14796, maskMove85), (EN.Certificate.SharedKeys.v14998, maskMove81), (EN.Certificate.SharedKeys.v15180, maskMove72), (EN.Certificate.SharedKeys.v15342, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-610935) 16777216, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06416, maskMove0), (EN.Certificate.SharedKeys.v16580, maskMove89), (EN.Certificate.SharedKeys.v17353, maskMove90), (EN.Certificate.SharedKeys.v18679, maskMove91), (EN.Certificate.SharedKeys.v19661, maskMove92), (EN.Certificate.SharedKeys.v18737, maskMove2), (EN.Certificate.SharedKeys.v19761, maskMove4), (EN.Certificate.SharedKeys.v23011, maskMove6), (EN.Certificate.SharedKeys.v23371, maskMove8), (EN.Certificate.SharedKeys.v22282, maskMove34), (EN.Certificate.SharedKeys.v24365, maskMove36), (EN.Certificate.SharedKeys.v25921, maskMove38), (EN.Certificate.SharedKeys.v26906, maskMove40), (EN.Certificate.SharedKeys.v26319, maskMove10), (EN.Certificate.SharedKeys.v27120, maskMove12), (EN.Certificate.SharedKeys.v30587, maskMove14), (EN.Certificate.SharedKeys.v31097, maskMove16), (EN.Certificate.SharedKeys.v25194, maskMove50), (EN.Certificate.SharedKeys.v25394, maskMove52), (EN.Certificate.SharedKeys.v28369, maskMove54), (EN.Certificate.SharedKeys.v29041, maskMove56), (EN.Certificate.SharedKeys.v28590, maskMove18), (EN.Certificate.SharedKeys.v29271, maskMove20), (EN.Certificate.SharedKeys.v31475, maskMove22), (EN.Certificate.SharedKeys.v31849, maskMove24), (EN.Certificate.SharedKeys.v32277, maskMove42), (EN.Certificate.SharedKeys.v32787, maskMove44), (EN.Certificate.SharedKeys.v33240, maskMove46), (EN.Certificate.SharedKeys.v33887, maskMove48), (EN.Certificate.SharedKeys.v33453, maskMove26), (EN.Certificate.SharedKeys.v33984, maskMove28), (EN.Certificate.SharedKeys.v34160, maskMove30), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1069153) 67108864, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06415, maskMove0), (EN.Certificate.SharedKeys.v16974, maskMove93), (EN.Certificate.SharedKeys.v17353, maskMove90), (EN.Certificate.SharedKeys.v19467, maskMove94), (EN.Certificate.SharedKeys.v19661, maskMove92), (EN.Certificate.SharedKeys.v19551, maskMove3), (EN.Certificate.SharedKeys.v19761, maskMove4), (EN.Certificate.SharedKeys.v23281, maskMove7), (EN.Certificate.SharedKeys.v23371, maskMove8), (EN.Certificate.SharedKeys.v24238, maskMove35), (EN.Certificate.SharedKeys.v24365, maskMove36), (EN.Certificate.SharedKeys.v26653, maskMove39), (EN.Certificate.SharedKeys.v26906, maskMove40), (EN.Certificate.SharedKeys.v27015, maskMove95), (EN.Certificate.SharedKeys.v27120, maskMove12), (EN.Certificate.SharedKeys.v31018, maskMove15), (EN.Certificate.SharedKeys.v31097, maskMove16), (EN.Certificate.SharedKeys.v24936, maskMove51), (EN.Certificate.SharedKeys.v25394, maskMove52), (EN.Certificate.SharedKeys.v27873, maskMove55), (EN.Certificate.SharedKeys.v29041, maskMove56), (EN.Certificate.SharedKeys.v29138, maskMove19), (EN.Certificate.SharedKeys.v29271, maskMove20), (EN.Certificate.SharedKeys.v31770, maskMove23), (EN.Certificate.SharedKeys.v31849, maskMove24), (EN.Certificate.SharedKeys.v32709, maskMove43), (EN.Certificate.SharedKeys.v32787, maskMove44), (EN.Certificate.SharedKeys.v33832, maskMove47), (EN.Certificate.SharedKeys.v33887, maskMove48), (EN.Certificate.SharedKeys.v33933, maskMove27), (EN.Certificate.SharedKeys.v33984, maskMove28), (EN.Certificate.SharedKeys.v34251, maskMove31), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1834005) 67108864, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06414, maskMove0), (EN.Certificate.SharedKeys.v18407, maskMove96), (EN.Certificate.SharedKeys.v18679, maskMove91), (EN.Certificate.SharedKeys.v19467, maskMove94), (EN.Certificate.SharedKeys.v19661, maskMove92), (EN.Certificate.SharedKeys.v22755, maskMove5), (EN.Certificate.SharedKeys.v23011, maskMove6), (EN.Certificate.SharedKeys.v23281, maskMove7), (EN.Certificate.SharedKeys.v23371, maskMove8), (EN.Certificate.SharedKeys.v25784, maskMove37), (EN.Certificate.SharedKeys.v25921, maskMove38), (EN.Certificate.SharedKeys.v26653, maskMove39), (EN.Certificate.SharedKeys.v26906, maskMove40), (EN.Certificate.SharedKeys.v30520, maskMove13), (EN.Certificate.SharedKeys.v30587, maskMove14), (EN.Certificate.SharedKeys.v31018, maskMove15), (EN.Certificate.SharedKeys.v31097, maskMove16), (EN.Certificate.SharedKeys.v27730, maskMove53), (EN.Certificate.SharedKeys.v28369, maskMove54), (EN.Certificate.SharedKeys.v27873, maskMove55), (EN.Certificate.SharedKeys.v29041, maskMove56), (EN.Certificate.SharedKeys.v31408, maskMove21), (EN.Certificate.SharedKeys.v31475, maskMove22), (EN.Certificate.SharedKeys.v31770, maskMove23), (EN.Certificate.SharedKeys.v31849, maskMove24), (EN.Certificate.SharedKeys.v33162, maskMove45), (EN.Certificate.SharedKeys.v33240, maskMove46), (EN.Certificate.SharedKeys.v33832, maskMove47), (EN.Certificate.SharedKeys.v33887, maskMove48), (EN.Certificate.SharedKeys.v34069, maskMove29), (EN.Certificate.SharedKeys.v34160, maskMove30), (EN.Certificate.SharedKeys.v34251, maskMove31), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-251041) 16777216, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06413, maskMove0), (EN.Certificate.SharedKeys.v18513, maskMove1), (EN.Certificate.SharedKeys.v18737, maskMove2), (EN.Certificate.SharedKeys.v19551, maskMove3), (EN.Certificate.SharedKeys.v19761, maskMove4), (EN.Certificate.SharedKeys.v22755, maskMove5), (EN.Certificate.SharedKeys.v23011, maskMove6), (EN.Certificate.SharedKeys.v23281, maskMove7), (EN.Certificate.SharedKeys.v23371, maskMove8), (EN.Certificate.SharedKeys.v26163, maskMove9), (EN.Certificate.SharedKeys.v26319, maskMove10), (EN.Certificate.SharedKeys.v27015, maskMove95), (EN.Certificate.SharedKeys.v27120, maskMove12), (EN.Certificate.SharedKeys.v30520, maskMove13), (EN.Certificate.SharedKeys.v30587, maskMove14), (EN.Certificate.SharedKeys.v31018, maskMove15), (EN.Certificate.SharedKeys.v31097, maskMove16), (EN.Certificate.SharedKeys.v28479, maskMove17), (EN.Certificate.SharedKeys.v28590, maskMove18), (EN.Certificate.SharedKeys.v29138, maskMove19), (EN.Certificate.SharedKeys.v29271, maskMove20), (EN.Certificate.SharedKeys.v31408, maskMove21), (EN.Certificate.SharedKeys.v31475, maskMove22), (EN.Certificate.SharedKeys.v31770, maskMove23), (EN.Certificate.SharedKeys.v31849, maskMove24), (EN.Certificate.SharedKeys.v33375, maskMove25), (EN.Certificate.SharedKeys.v33453, maskMove26), (EN.Certificate.SharedKeys.v33933, maskMove27), (EN.Certificate.SharedKeys.v33984, maskMove28), (EN.Certificate.SharedKeys.v34069, maskMove29), (EN.Certificate.SharedKeys.v34160, maskMove30), (EN.Certificate.SharedKeys.v34251, maskMove31), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-375359) 33554432, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06412, maskMove0), (EN.Certificate.SharedKeys.v21868, maskMove33), (EN.Certificate.SharedKeys.v22282, maskMove34), (EN.Certificate.SharedKeys.v24238, maskMove35), (EN.Certificate.SharedKeys.v24365, maskMove36), (EN.Certificate.SharedKeys.v25784, maskMove37), (EN.Certificate.SharedKeys.v25921, maskMove38), (EN.Certificate.SharedKeys.v26653, maskMove39), (EN.Certificate.SharedKeys.v26906, maskMove40), (EN.Certificate.SharedKeys.v26163, maskMove9), (EN.Certificate.SharedKeys.v26319, maskMove10), (EN.Certificate.SharedKeys.v27015, maskMove95), (EN.Certificate.SharedKeys.v27120, maskMove12), (EN.Certificate.SharedKeys.v30520, maskMove13), (EN.Certificate.SharedKeys.v30587, maskMove14), (EN.Certificate.SharedKeys.v31018, maskMove15), (EN.Certificate.SharedKeys.v31097, maskMove16), (EN.Certificate.SharedKeys.v32211, maskMove41), (EN.Certificate.SharedKeys.v32277, maskMove42), (EN.Certificate.SharedKeys.v32709, maskMove43), (EN.Certificate.SharedKeys.v32787, maskMove44), (EN.Certificate.SharedKeys.v33162, maskMove45), (EN.Certificate.SharedKeys.v33240, maskMove46), (EN.Certificate.SharedKeys.v33832, maskMove47), (EN.Certificate.SharedKeys.v33887, maskMove48), (EN.Certificate.SharedKeys.v33375, maskMove25), (EN.Certificate.SharedKeys.v33453, maskMove26), (EN.Certificate.SharedKeys.v33933, maskMove27), (EN.Certificate.SharedKeys.v33984, maskMove28), (EN.Certificate.SharedKeys.v34069, maskMove29), (EN.Certificate.SharedKeys.v34160, maskMove30), (EN.Certificate.SharedKeys.v34251, maskMove31), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-137699) 16777216, #[(⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06411, maskMove0), (EN.Certificate.SharedKeys.v24716, maskMove49), (EN.Certificate.SharedKeys.v25194, maskMove50), (EN.Certificate.SharedKeys.v24936, maskMove51), (EN.Certificate.SharedKeys.v25394, maskMove52), (EN.Certificate.SharedKeys.v27730, maskMove53), (EN.Certificate.SharedKeys.v28369, maskMove54), (EN.Certificate.SharedKeys.v27873, maskMove55), (EN.Certificate.SharedKeys.v29041, maskMove56), (EN.Certificate.SharedKeys.v28479, maskMove17), (EN.Certificate.SharedKeys.v28590, maskMove18), (EN.Certificate.SharedKeys.v29138, maskMove19), (EN.Certificate.SharedKeys.v29271, maskMove20), (EN.Certificate.SharedKeys.v31408, maskMove21), (EN.Certificate.SharedKeys.v31475, maskMove22), (EN.Certificate.SharedKeys.v31770, maskMove23), (EN.Certificate.SharedKeys.v31849, maskMove24), (EN.Certificate.SharedKeys.v32211, maskMove41), (EN.Certificate.SharedKeys.v32277, maskMove42), (EN.Certificate.SharedKeys.v32709, maskMove43), (EN.Certificate.SharedKeys.v32787, maskMove44), (EN.Certificate.SharedKeys.v33162, maskMove45), (EN.Certificate.SharedKeys.v33240, maskMove46), (EN.Certificate.SharedKeys.v33832, maskMove47), (EN.Certificate.SharedKeys.v33887, maskMove48), (EN.Certificate.SharedKeys.v33375, maskMove25), (EN.Certificate.SharedKeys.v33453, maskMove26), (EN.Certificate.SharedKeys.v33933, maskMove27), (EN.Certificate.SharedKeys.v33984, maskMove28), (EN.Certificate.SharedKeys.v34069, maskMove29), (EN.Certificate.SharedKeys.v34160, maskMove30), (EN.Certificate.SharedKeys.v34251, maskMove31), (EN.Certificate.SharedKeys.v34356, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-231025) 33554432, #[(⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02896, maskMove57), (EN.Certificate.SharedKeys.v06423, maskMove58), (EN.Certificate.SharedKeys.v07903, maskMove59), (EN.Certificate.SharedKeys.v10239, maskMove60), (EN.Certificate.SharedKeys.v10778, maskMove61), (EN.Certificate.SharedKeys.v10438, maskMove62), (EN.Certificate.SharedKeys.v11292, maskMove63), (EN.Certificate.SharedKeys.v13648, maskMove64), (EN.Certificate.SharedKeys.v14087, maskMove65), (EN.Certificate.SharedKeys.v12599, maskMove66), (EN.Certificate.SharedKeys.v13224, maskMove67), (EN.Certificate.SharedKeys.v13712, maskMove68), (EN.Certificate.SharedKeys.v14161, maskMove69), (EN.Certificate.SharedKeys.v14701, maskMove70), (EN.Certificate.SharedKeys.v14932, maskMove71), (EN.Certificate.SharedKeys.v15187, maskMove72), (EN.Certificate.SharedKeys.v15349, maskMove73)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-520507) 67108864, #[(⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02901, maskMove57), (EN.Certificate.SharedKeys.v05731, maskMove74), (EN.Certificate.SharedKeys.v07903, maskMove59), (EN.Certificate.SharedKeys.v07946, maskMove75), (EN.Certificate.SharedKeys.v10778, maskMove61), (EN.Certificate.SharedKeys.v10096, maskMove76), (EN.Certificate.SharedKeys.v11292, maskMove63), (EN.Certificate.SharedKeys.v13174, maskMove77), (EN.Certificate.SharedKeys.v14087, maskMove65), (EN.Certificate.SharedKeys.v10127, maskMove97), (EN.Certificate.SharedKeys.v13224, maskMove67), (EN.Certificate.SharedKeys.v11384, maskMove79), (EN.Certificate.SharedKeys.v14161, maskMove69), (EN.Certificate.SharedKeys.v14620, maskMove98), (EN.Certificate.SharedKeys.v14932, maskMove71), (EN.Certificate.SharedKeys.v15012, maskMove81), (EN.Certificate.SharedKeys.v15349, maskMove73)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-121549) 33554432, #[(⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02895, maskMove0), (EN.Certificate.SharedKeys.v06610, maskMove1), (EN.Certificate.SharedKeys.v07946, maskMove2), (EN.Certificate.SharedKeys.v10239, maskMove3), (EN.Certificate.SharedKeys.v10778, maskMove4), (EN.Certificate.SharedKeys.v12626, maskMove5), (EN.Certificate.SharedKeys.v13174, maskMove6), (EN.Certificate.SharedKeys.v13648, maskMove7), (EN.Certificate.SharedKeys.v14087, maskMove8), (EN.Certificate.SharedKeys.v10673, maskMove9), (EN.Certificate.SharedKeys.v11384, maskMove10), (EN.Certificate.SharedKeys.v13712, maskMove11), (EN.Certificate.SharedKeys.v14161, maskMove12), (EN.Certificate.SharedKeys.v14821, maskMove13), (EN.Certificate.SharedKeys.v15012, maskMove14), (EN.Certificate.SharedKeys.v15187, maskMove15), (EN.Certificate.SharedKeys.v15349, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-15737) 4194304, #[(⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02894, maskMove0), (EN.Certificate.SharedKeys.v08835, maskMove17), (EN.Certificate.SharedKeys.v10096, maskMove18), (EN.Certificate.SharedKeys.v10438, maskMove19), (EN.Certificate.SharedKeys.v11292, maskMove20), (EN.Certificate.SharedKeys.v12626, maskMove5), (EN.Certificate.SharedKeys.v13174, maskMove6), (EN.Certificate.SharedKeys.v13648, maskMove7), (EN.Certificate.SharedKeys.v14087, maskMove8), (EN.Certificate.SharedKeys.v13554, maskMove21), (EN.Certificate.SharedKeys.v14620, maskMove22), (EN.Certificate.SharedKeys.v14701, maskMove23), (EN.Certificate.SharedKeys.v14932, maskMove24), (EN.Certificate.SharedKeys.v14821, maskMove13), (EN.Certificate.SharedKeys.v15012, maskMove14), (EN.Certificate.SharedKeys.v15187, maskMove15), (EN.Certificate.SharedKeys.v15349, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (49173) 67108864, #[(⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02893, maskMove0), (EN.Certificate.SharedKeys.v08736, maskMove25), (EN.Certificate.SharedKeys.v10127, maskMove26), (EN.Certificate.SharedKeys.v12599, maskMove27), (EN.Certificate.SharedKeys.v13224, maskMove28), (EN.Certificate.SharedKeys.v10673, maskMove9), (EN.Certificate.SharedKeys.v11384, maskMove10), (EN.Certificate.SharedKeys.v13712, maskMove11), (EN.Certificate.SharedKeys.v14161, maskMove12), (EN.Certificate.SharedKeys.v13554, maskMove21), (EN.Certificate.SharedKeys.v14620, maskMove22), (EN.Certificate.SharedKeys.v14701, maskMove23), (EN.Certificate.SharedKeys.v14932, maskMove24), (EN.Certificate.SharedKeys.v14821, maskMove13), (EN.Certificate.SharedKeys.v15012, maskMove14), (EN.Certificate.SharedKeys.v15187, maskMove15), (EN.Certificate.SharedKeys.v15349, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-120657) 16777216, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06423, maskMove29), (EN.Certificate.SharedKeys.v16581, maskMove30), (EN.Certificate.SharedKeys.v17354, maskMove31), (EN.Certificate.SharedKeys.v18681, maskMove32), (EN.Certificate.SharedKeys.v19663, maskMove33), (EN.Certificate.SharedKeys.v18739, maskMove34), (EN.Certificate.SharedKeys.v19762, maskMove35), (EN.Certificate.SharedKeys.v23013, maskMove36), (EN.Certificate.SharedKeys.v23372, maskMove37), (EN.Certificate.SharedKeys.v22272, maskMove38), (EN.Certificate.SharedKeys.v24366, maskMove39), (EN.Certificate.SharedKeys.v25923, maskMove40), (EN.Certificate.SharedKeys.v26908, maskMove41), (EN.Certificate.SharedKeys.v26318, maskMove42), (EN.Certificate.SharedKeys.v27121, maskMove43), (EN.Certificate.SharedKeys.v30588, maskMove44), (EN.Certificate.SharedKeys.v31098, maskMove45), (EN.Certificate.SharedKeys.v25195, maskMove46), (EN.Certificate.SharedKeys.v25396, maskMove47), (EN.Certificate.SharedKeys.v28371, maskMove48), (EN.Certificate.SharedKeys.v29043, maskMove49), (EN.Certificate.SharedKeys.v28592, maskMove50), (EN.Certificate.SharedKeys.v29273, maskMove51), (EN.Certificate.SharedKeys.v31477, maskMove52), (EN.Certificate.SharedKeys.v31851, maskMove53), (EN.Certificate.SharedKeys.v32278, maskMove54), (EN.Certificate.SharedKeys.v32788, maskMove55), (EN.Certificate.SharedKeys.v33241, maskMove56), (EN.Certificate.SharedKeys.v33888, maskMove57), (EN.Certificate.SharedKeys.v33454, maskMove58), (EN.Certificate.SharedKeys.v33985, maskMove59), (EN.Certificate.SharedKeys.v34161, maskMove60), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (440229) 67108864, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06422, maskMove29), (EN.Certificate.SharedKeys.v16975, maskMove62), (EN.Certificate.SharedKeys.v17354, maskMove31), (EN.Certificate.SharedKeys.v19468, maskMove63), (EN.Certificate.SharedKeys.v19663, maskMove33), (EN.Certificate.SharedKeys.v19552, maskMove64), (EN.Certificate.SharedKeys.v19762, maskMove35), (EN.Certificate.SharedKeys.v23282, maskMove65), (EN.Certificate.SharedKeys.v23372, maskMove37), (EN.Certificate.SharedKeys.v24238, maskMove66), (EN.Certificate.SharedKeys.v24366, maskMove39), (EN.Certificate.SharedKeys.v26654, maskMove67), (EN.Certificate.SharedKeys.v26908, maskMove41), (EN.Certificate.SharedKeys.v27015, maskMove68), (EN.Certificate.SharedKeys.v27121, maskMove43), (EN.Certificate.SharedKeys.v31019, maskMove69), (EN.Certificate.SharedKeys.v31098, maskMove45), (EN.Certificate.SharedKeys.v24938, maskMove70), (EN.Certificate.SharedKeys.v25396, maskMove47), (EN.Certificate.SharedKeys.v27875, maskMove71), (EN.Certificate.SharedKeys.v29043, maskMove49), (EN.Certificate.SharedKeys.v29140, maskMove72), (EN.Certificate.SharedKeys.v29273, maskMove51), (EN.Certificate.SharedKeys.v31772, maskMove73), (EN.Certificate.SharedKeys.v31851, maskMove53), (EN.Certificate.SharedKeys.v32710, maskMove74), (EN.Certificate.SharedKeys.v32788, maskMove55), (EN.Certificate.SharedKeys.v33833, maskMove75), (EN.Certificate.SharedKeys.v33888, maskMove57), (EN.Certificate.SharedKeys.v33934, maskMove76), (EN.Certificate.SharedKeys.v33985, maskMove59), (EN.Certificate.SharedKeys.v34252, maskMove77), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-9293) 1048576, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06421, maskMove29), (EN.Certificate.SharedKeys.v18412, maskMove78), (EN.Certificate.SharedKeys.v18681, maskMove32), (EN.Certificate.SharedKeys.v19468, maskMove63), (EN.Certificate.SharedKeys.v19663, maskMove33), (EN.Certificate.SharedKeys.v22756, maskMove79), (EN.Certificate.SharedKeys.v23013, maskMove36), (EN.Certificate.SharedKeys.v23282, maskMove65), (EN.Certificate.SharedKeys.v23372, maskMove37), (EN.Certificate.SharedKeys.v25794, maskMove80), (EN.Certificate.SharedKeys.v25923, maskMove40), (EN.Certificate.SharedKeys.v26654, maskMove67), (EN.Certificate.SharedKeys.v26908, maskMove41), (EN.Certificate.SharedKeys.v30521, maskMove81), (EN.Certificate.SharedKeys.v30588, maskMove44), (EN.Certificate.SharedKeys.v31019, maskMove69), (EN.Certificate.SharedKeys.v31098, maskMove45), (EN.Certificate.SharedKeys.v27732, maskMove82), (EN.Certificate.SharedKeys.v28371, maskMove48), (EN.Certificate.SharedKeys.v27875, maskMove71), (EN.Certificate.SharedKeys.v29043, maskMove49), (EN.Certificate.SharedKeys.v31410, maskMove83), (EN.Certificate.SharedKeys.v31477, maskMove52), (EN.Certificate.SharedKeys.v31772, maskMove73), (EN.Certificate.SharedKeys.v31851, maskMove53), (EN.Certificate.SharedKeys.v33163, maskMove84), (EN.Certificate.SharedKeys.v33241, maskMove56), (EN.Certificate.SharedKeys.v33833, maskMove75), (EN.Certificate.SharedKeys.v33888, maskMove57), (EN.Certificate.SharedKeys.v34070, maskMove85), (EN.Certificate.SharedKeys.v34161, maskMove60), (EN.Certificate.SharedKeys.v34252, maskMove77), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-52521) 33554432, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06420, maskMove29), (EN.Certificate.SharedKeys.v18514, maskMove86), (EN.Certificate.SharedKeys.v18739, maskMove34), (EN.Certificate.SharedKeys.v19552, maskMove64), (EN.Certificate.SharedKeys.v19762, maskMove35), (EN.Certificate.SharedKeys.v22756, maskMove79), (EN.Certificate.SharedKeys.v23013, maskMove36), (EN.Certificate.SharedKeys.v23282, maskMove65), (EN.Certificate.SharedKeys.v23372, maskMove37), (EN.Certificate.SharedKeys.v26162, maskMove87), (EN.Certificate.SharedKeys.v26318, maskMove42), (EN.Certificate.SharedKeys.v27015, maskMove68), (EN.Certificate.SharedKeys.v27121, maskMove43), (EN.Certificate.SharedKeys.v30521, maskMove81), (EN.Certificate.SharedKeys.v30588, maskMove44), (EN.Certificate.SharedKeys.v31019, maskMove69), (EN.Certificate.SharedKeys.v31098, maskMove45), (EN.Certificate.SharedKeys.v28481, maskMove88), (EN.Certificate.SharedKeys.v28592, maskMove50), (EN.Certificate.SharedKeys.v29140, maskMove72), (EN.Certificate.SharedKeys.v29273, maskMove51), (EN.Certificate.SharedKeys.v31410, maskMove83), (EN.Certificate.SharedKeys.v31477, maskMove52), (EN.Certificate.SharedKeys.v31772, maskMove73), (EN.Certificate.SharedKeys.v31851, maskMove53), (EN.Certificate.SharedKeys.v33376, maskMove89), (EN.Certificate.SharedKeys.v33454, maskMove58), (EN.Certificate.SharedKeys.v33934, maskMove76), (EN.Certificate.SharedKeys.v33985, maskMove59), (EN.Certificate.SharedKeys.v34070, maskMove85), (EN.Certificate.SharedKeys.v34161, maskMove60), (EN.Certificate.SharedKeys.v34252, maskMove77), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-59443) 67108864, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06419, maskMove29), (EN.Certificate.SharedKeys.v21859, maskMove90), (EN.Certificate.SharedKeys.v22272, maskMove38), (EN.Certificate.SharedKeys.v24238, maskMove66), (EN.Certificate.SharedKeys.v24366, maskMove39), (EN.Certificate.SharedKeys.v25794, maskMove80), (EN.Certificate.SharedKeys.v25923, maskMove40), (EN.Certificate.SharedKeys.v26654, maskMove67), (EN.Certificate.SharedKeys.v26908, maskMove41), (EN.Certificate.SharedKeys.v26162, maskMove87), (EN.Certificate.SharedKeys.v26318, maskMove42), (EN.Certificate.SharedKeys.v27015, maskMove68), (EN.Certificate.SharedKeys.v27121, maskMove43), (EN.Certificate.SharedKeys.v30521, maskMove81), (EN.Certificate.SharedKeys.v30588, maskMove44), (EN.Certificate.SharedKeys.v31019, maskMove69), (EN.Certificate.SharedKeys.v31098, maskMove45), (EN.Certificate.SharedKeys.v32212, maskMove91), (EN.Certificate.SharedKeys.v32278, maskMove54), (EN.Certificate.SharedKeys.v32710, maskMove74), (EN.Certificate.SharedKeys.v32788, maskMove55), (EN.Certificate.SharedKeys.v33163, maskMove84), (EN.Certificate.SharedKeys.v33241, maskMove56), (EN.Certificate.SharedKeys.v33833, maskMove75), (EN.Certificate.SharedKeys.v33888, maskMove57), (EN.Certificate.SharedKeys.v33376, maskMove89), (EN.Certificate.SharedKeys.v33454, maskMove58), (EN.Certificate.SharedKeys.v33934, maskMove76), (EN.Certificate.SharedKeys.v33985, maskMove59), (EN.Certificate.SharedKeys.v34070, maskMove85), (EN.Certificate.SharedKeys.v34161, maskMove60), (EN.Certificate.SharedKeys.v34252, maskMove77), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2142057) 67108864, #[(⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06418, maskMove29), (EN.Certificate.SharedKeys.v24717, maskMove92), (EN.Certificate.SharedKeys.v25195, maskMove46), (EN.Certificate.SharedKeys.v24938, maskMove70), (EN.Certificate.SharedKeys.v25396, maskMove47), (EN.Certificate.SharedKeys.v27732, maskMove82), (EN.Certificate.SharedKeys.v28371, maskMove48), (EN.Certificate.SharedKeys.v27875, maskMove71), (EN.Certificate.SharedKeys.v29043, maskMove49), (EN.Certificate.SharedKeys.v28481, maskMove88), (EN.Certificate.SharedKeys.v28592, maskMove50), (EN.Certificate.SharedKeys.v29140, maskMove72), (EN.Certificate.SharedKeys.v29273, maskMove51), (EN.Certificate.SharedKeys.v31410, maskMove83), (EN.Certificate.SharedKeys.v31477, maskMove52), (EN.Certificate.SharedKeys.v31772, maskMove73), (EN.Certificate.SharedKeys.v31851, maskMove53), (EN.Certificate.SharedKeys.v32212, maskMove91), (EN.Certificate.SharedKeys.v32278, maskMove54), (EN.Certificate.SharedKeys.v32710, maskMove74), (EN.Certificate.SharedKeys.v32788, maskMove55), (EN.Certificate.SharedKeys.v33163, maskMove84), (EN.Certificate.SharedKeys.v33241, maskMove56), (EN.Certificate.SharedKeys.v33833, maskMove75), (EN.Certificate.SharedKeys.v33888, maskMove57), (EN.Certificate.SharedKeys.v33376, maskMove89), (EN.Certificate.SharedKeys.v33454, maskMove58), (EN.Certificate.SharedKeys.v33934, maskMove76), (EN.Certificate.SharedKeys.v33985, maskMove59), (EN.Certificate.SharedKeys.v34070, maskMove85), (EN.Certificate.SharedKeys.v34161, maskMove60), (EN.Certificate.SharedKeys.v34252, maskMove77), (EN.Certificate.SharedKeys.v34357, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (289611) 67108864, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06430, maskMove29), (EN.Certificate.SharedKeys.v16582, maskMove30), (EN.Certificate.SharedKeys.v17355, maskMove31), (EN.Certificate.SharedKeys.v18682, maskMove32), (EN.Certificate.SharedKeys.v19664, maskMove33), (EN.Certificate.SharedKeys.v18740, maskMove34), (EN.Certificate.SharedKeys.v19763, maskMove35), (EN.Certificate.SharedKeys.v23014, maskMove36), (EN.Certificate.SharedKeys.v23373, maskMove37), (EN.Certificate.SharedKeys.v22284, maskMove38), (EN.Certificate.SharedKeys.v24367, maskMove39), (EN.Certificate.SharedKeys.v25924, maskMove40), (EN.Certificate.SharedKeys.v26909, maskMove41), (EN.Certificate.SharedKeys.v26320, maskMove42), (EN.Certificate.SharedKeys.v27122, maskMove43), (EN.Certificate.SharedKeys.v30589, maskMove44), (EN.Certificate.SharedKeys.v31099, maskMove45), (EN.Certificate.SharedKeys.v25193, maskMove46), (EN.Certificate.SharedKeys.v25395, maskMove47), (EN.Certificate.SharedKeys.v28370, maskMove48), (EN.Certificate.SharedKeys.v29042, maskMove49), (EN.Certificate.SharedKeys.v28591, maskMove50), (EN.Certificate.SharedKeys.v29272, maskMove51), (EN.Certificate.SharedKeys.v31476, maskMove52), (EN.Certificate.SharedKeys.v31850, maskMove53), (EN.Certificate.SharedKeys.v32279, maskMove54), (EN.Certificate.SharedKeys.v32789, maskMove55), (EN.Certificate.SharedKeys.v33242, maskMove56), (EN.Certificate.SharedKeys.v33889, maskMove57), (EN.Certificate.SharedKeys.v33455, maskMove58), (EN.Certificate.SharedKeys.v33986, maskMove59), (EN.Certificate.SharedKeys.v34162, maskMove60), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (286515) 33554432, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06429, maskMove29), (EN.Certificate.SharedKeys.v16976, maskMove62), (EN.Certificate.SharedKeys.v17355, maskMove31), (EN.Certificate.SharedKeys.v19469, maskMove63), (EN.Certificate.SharedKeys.v19664, maskMove33), (EN.Certificate.SharedKeys.v19553, maskMove64), (EN.Certificate.SharedKeys.v19763, maskMove35), (EN.Certificate.SharedKeys.v23283, maskMove65), (EN.Certificate.SharedKeys.v23373, maskMove37), (EN.Certificate.SharedKeys.v24239, maskMove93), (EN.Certificate.SharedKeys.v24367, maskMove39), (EN.Certificate.SharedKeys.v26655, maskMove67), (EN.Certificate.SharedKeys.v26909, maskMove41), (EN.Certificate.SharedKeys.v27016, maskMove68), (EN.Certificate.SharedKeys.v27122, maskMove43), (EN.Certificate.SharedKeys.v31020, maskMove69), (EN.Certificate.SharedKeys.v31099, maskMove45), (EN.Certificate.SharedKeys.v24937, maskMove70), (EN.Certificate.SharedKeys.v25395, maskMove47), (EN.Certificate.SharedKeys.v27874, maskMove71), (EN.Certificate.SharedKeys.v29042, maskMove49), (EN.Certificate.SharedKeys.v29139, maskMove72), (EN.Certificate.SharedKeys.v29272, maskMove51), (EN.Certificate.SharedKeys.v31771, maskMove73), (EN.Certificate.SharedKeys.v31850, maskMove53), (EN.Certificate.SharedKeys.v32711, maskMove74), (EN.Certificate.SharedKeys.v32789, maskMove55), (EN.Certificate.SharedKeys.v33834, maskMove75), (EN.Certificate.SharedKeys.v33889, maskMove57), (EN.Certificate.SharedKeys.v33935, maskMove76), (EN.Certificate.SharedKeys.v33986, maskMove59), (EN.Certificate.SharedKeys.v34253, maskMove77), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-59499) 8388608, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06428, maskMove29), (EN.Certificate.SharedKeys.v18413, maskMove78), (EN.Certificate.SharedKeys.v18682, maskMove32), (EN.Certificate.SharedKeys.v19469, maskMove63), (EN.Certificate.SharedKeys.v19664, maskMove33), (EN.Certificate.SharedKeys.v22757, maskMove79), (EN.Certificate.SharedKeys.v23014, maskMove36), (EN.Certificate.SharedKeys.v23283, maskMove65), (EN.Certificate.SharedKeys.v23373, maskMove37), (EN.Certificate.SharedKeys.v25795, maskMove80), (EN.Certificate.SharedKeys.v25924, maskMove40), (EN.Certificate.SharedKeys.v26655, maskMove67), (EN.Certificate.SharedKeys.v26909, maskMove41), (EN.Certificate.SharedKeys.v30522, maskMove81), (EN.Certificate.SharedKeys.v30589, maskMove44), (EN.Certificate.SharedKeys.v31020, maskMove69), (EN.Certificate.SharedKeys.v31099, maskMove45), (EN.Certificate.SharedKeys.v27731, maskMove82), (EN.Certificate.SharedKeys.v28370, maskMove48), (EN.Certificate.SharedKeys.v27874, maskMove71), (EN.Certificate.SharedKeys.v29042, maskMove49), (EN.Certificate.SharedKeys.v31409, maskMove83), (EN.Certificate.SharedKeys.v31476, maskMove52), (EN.Certificate.SharedKeys.v31771, maskMove73), (EN.Certificate.SharedKeys.v31850, maskMove53), (EN.Certificate.SharedKeys.v33164, maskMove84), (EN.Certificate.SharedKeys.v33242, maskMove56), (EN.Certificate.SharedKeys.v33834, maskMove75), (EN.Certificate.SharedKeys.v33889, maskMove57), (EN.Certificate.SharedKeys.v34071, maskMove85), (EN.Certificate.SharedKeys.v34162, maskMove60), (EN.Certificate.SharedKeys.v34253, maskMove77), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-27635) 16777216, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06427, maskMove29), (EN.Certificate.SharedKeys.v18515, maskMove86), (EN.Certificate.SharedKeys.v18740, maskMove34), (EN.Certificate.SharedKeys.v19553, maskMove64), (EN.Certificate.SharedKeys.v19763, maskMove35), (EN.Certificate.SharedKeys.v22757, maskMove79), (EN.Certificate.SharedKeys.v23014, maskMove36), (EN.Certificate.SharedKeys.v23283, maskMove65), (EN.Certificate.SharedKeys.v23373, maskMove37), (EN.Certificate.SharedKeys.v26164, maskMove87), (EN.Certificate.SharedKeys.v26320, maskMove42), (EN.Certificate.SharedKeys.v27016, maskMove68), (EN.Certificate.SharedKeys.v27122, maskMove43), (EN.Certificate.SharedKeys.v30522, maskMove81), (EN.Certificate.SharedKeys.v30589, maskMove44), (EN.Certificate.SharedKeys.v31020, maskMove69), (EN.Certificate.SharedKeys.v31099, maskMove45), (EN.Certificate.SharedKeys.v28480, maskMove88), (EN.Certificate.SharedKeys.v28591, maskMove50), (EN.Certificate.SharedKeys.v29139, maskMove72), (EN.Certificate.SharedKeys.v29272, maskMove51), (EN.Certificate.SharedKeys.v31409, maskMove83), (EN.Certificate.SharedKeys.v31476, maskMove52), (EN.Certificate.SharedKeys.v31771, maskMove73), (EN.Certificate.SharedKeys.v31850, maskMove53), (EN.Certificate.SharedKeys.v33377, maskMove89), (EN.Certificate.SharedKeys.v33455, maskMove58), (EN.Certificate.SharedKeys.v33935, maskMove76), (EN.Certificate.SharedKeys.v33986, maskMove59), (EN.Certificate.SharedKeys.v34071, maskMove85), (EN.Certificate.SharedKeys.v34162, maskMove60), (EN.Certificate.SharedKeys.v34253, maskMove77), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1339) 67108864, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06426, maskMove29), (EN.Certificate.SharedKeys.v21869, maskMove90), (EN.Certificate.SharedKeys.v22284, maskMove38), (EN.Certificate.SharedKeys.v24239, maskMove93), (EN.Certificate.SharedKeys.v24367, maskMove39), (EN.Certificate.SharedKeys.v25795, maskMove80), (EN.Certificate.SharedKeys.v25924, maskMove40), (EN.Certificate.SharedKeys.v26655, maskMove67), (EN.Certificate.SharedKeys.v26909, maskMove41), (EN.Certificate.SharedKeys.v26164, maskMove87), (EN.Certificate.SharedKeys.v26320, maskMove42), (EN.Certificate.SharedKeys.v27016, maskMove68), (EN.Certificate.SharedKeys.v27122, maskMove43), (EN.Certificate.SharedKeys.v30522, maskMove81), (EN.Certificate.SharedKeys.v30589, maskMove44), (EN.Certificate.SharedKeys.v31020, maskMove69), (EN.Certificate.SharedKeys.v31099, maskMove45), (EN.Certificate.SharedKeys.v32213, maskMove91), (EN.Certificate.SharedKeys.v32279, maskMove54), (EN.Certificate.SharedKeys.v32711, maskMove74), (EN.Certificate.SharedKeys.v32789, maskMove55), (EN.Certificate.SharedKeys.v33164, maskMove84), (EN.Certificate.SharedKeys.v33242, maskMove56), (EN.Certificate.SharedKeys.v33834, maskMove75), (EN.Certificate.SharedKeys.v33889, maskMove57), (EN.Certificate.SharedKeys.v33377, maskMove89), (EN.Certificate.SharedKeys.v33455, maskMove58), (EN.Certificate.SharedKeys.v33935, maskMove76), (EN.Certificate.SharedKeys.v33986, maskMove59), (EN.Certificate.SharedKeys.v34071, maskMove85), (EN.Certificate.SharedKeys.v34162, maskMove60), (EN.Certificate.SharedKeys.v34253, maskMove77), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (13287) 16777216, #[(⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06425, maskMove29), (EN.Certificate.SharedKeys.v24715, maskMove92), (EN.Certificate.SharedKeys.v25193, maskMove46), (EN.Certificate.SharedKeys.v24937, maskMove70), (EN.Certificate.SharedKeys.v25395, maskMove47), (EN.Certificate.SharedKeys.v27731, maskMove82), (EN.Certificate.SharedKeys.v28370, maskMove48), (EN.Certificate.SharedKeys.v27874, maskMove71), (EN.Certificate.SharedKeys.v29042, maskMove49), (EN.Certificate.SharedKeys.v28480, maskMove88), (EN.Certificate.SharedKeys.v28591, maskMove50), (EN.Certificate.SharedKeys.v29139, maskMove72), (EN.Certificate.SharedKeys.v29272, maskMove51), (EN.Certificate.SharedKeys.v31409, maskMove83), (EN.Certificate.SharedKeys.v31476, maskMove52), (EN.Certificate.SharedKeys.v31771, maskMove73), (EN.Certificate.SharedKeys.v31850, maskMove53), (EN.Certificate.SharedKeys.v32213, maskMove91), (EN.Certificate.SharedKeys.v32279, maskMove54), (EN.Certificate.SharedKeys.v32711, maskMove74), (EN.Certificate.SharedKeys.v32789, maskMove55), (EN.Certificate.SharedKeys.v33164, maskMove84), (EN.Certificate.SharedKeys.v33242, maskMove56), (EN.Certificate.SharedKeys.v33834, maskMove75), (EN.Certificate.SharedKeys.v33889, maskMove57), (EN.Certificate.SharedKeys.v33377, maskMove89), (EN.Certificate.SharedKeys.v33455, maskMove58), (EN.Certificate.SharedKeys.v33935, maskMove76), (EN.Certificate.SharedKeys.v33986, maskMove59), (EN.Certificate.SharedKeys.v34071, maskMove85), (EN.Certificate.SharedKeys.v34162, maskMove60), (EN.Certificate.SharedKeys.v34253, maskMove77), (EN.Certificate.SharedKeys.v34358, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (31195) 33554432, #[(⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02813, maskMove0), (EN.Certificate.SharedKeys.v06437, maskMove1), (EN.Certificate.SharedKeys.v07877, maskMove2), (EN.Certificate.SharedKeys.v10224, maskMove94), (EN.Certificate.SharedKeys.v10736, maskMove4), (EN.Certificate.SharedKeys.v12597, maskMove5), (EN.Certificate.SharedKeys.v13148, maskMove6), (EN.Certificate.SharedKeys.v13632, maskMove95), (EN.Certificate.SharedKeys.v14061, maskMove8), (EN.Certificate.SharedKeys.v10452, maskMove9), (EN.Certificate.SharedKeys.v11273, maskMove10), (EN.Certificate.SharedKeys.v13633, maskMove11), (EN.Certificate.SharedKeys.v14062, maskMove12), (EN.Certificate.SharedKeys.v14700, maskMove13), (EN.Certificate.SharedKeys.v14904, maskMove96), (EN.Certificate.SharedKeys.v15135, maskMove15), (EN.Certificate.SharedKeys.v15297, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07344
end
