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
namespace EN.Certificate.ReplayDegreeRows.Rows07104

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
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1193737) 16777216, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06246, maskMove0), (EN.Certificate.SharedKeys.v18025, maskMove1), (EN.Certificate.SharedKeys.v18641, maskMove2), (EN.Certificate.SharedKeys.v19440, maskMove3), (EN.Certificate.SharedKeys.v19612, maskMove4), (EN.Certificate.SharedKeys.v22714, maskMove5), (EN.Certificate.SharedKeys.v22961, maskMove6), (EN.Certificate.SharedKeys.v23246, maskMove7), (EN.Certificate.SharedKeys.v23335, maskMove8), (EN.Certificate.SharedKeys.v24761, maskMove9), (EN.Certificate.SharedKeys.v25872, maskMove10), (EN.Certificate.SharedKeys.v26602, maskMove11), (EN.Certificate.SharedKeys.v26845, maskMove12), (EN.Certificate.SharedKeys.v30490, maskMove13), (EN.Certificate.SharedKeys.v30538, maskMove14), (EN.Certificate.SharedKeys.v30981, maskMove15), (EN.Certificate.SharedKeys.v31038, maskMove16), (EN.Certificate.SharedKeys.v27477, maskMove17), (EN.Certificate.SharedKeys.v28327, maskMove18), (EN.Certificate.SharedKeys.v27841, maskMove19), (EN.Certificate.SharedKeys.v29019, maskMove20), (EN.Certificate.SharedKeys.v31380, maskMove21), (EN.Certificate.SharedKeys.v31426, maskMove22), (EN.Certificate.SharedKeys.v31736, maskMove23), (EN.Certificate.SharedKeys.v31790, maskMove24), (EN.Certificate.SharedKeys.v33093, maskMove25), (EN.Certificate.SharedKeys.v33135, maskMove26), (EN.Certificate.SharedKeys.v33204, maskMove27), (EN.Certificate.SharedKeys.v33282, maskMove28), (EN.Certificate.SharedKeys.v33561, maskMove29), (EN.Certificate.SharedKeys.v33639, maskMove30), (EN.Certificate.SharedKeys.v33717, maskMove31), (EN.Certificate.SharedKeys.v33808, maskMove32)]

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
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-266401) 67108864, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06245, maskMove0), (EN.Certificate.SharedKeys.v18438, maskMove33), (EN.Certificate.SharedKeys.v18714, maskMove34), (EN.Certificate.SharedKeys.v19511, maskMove35), (EN.Certificate.SharedKeys.v19733, maskMove36), (EN.Certificate.SharedKeys.v22714, maskMove5), (EN.Certificate.SharedKeys.v22961, maskMove6), (EN.Certificate.SharedKeys.v23246, maskMove7), (EN.Certificate.SharedKeys.v23335, maskMove8), (EN.Certificate.SharedKeys.v26075, maskMove37), (EN.Certificate.SharedKeys.v26295, maskMove38), (EN.Certificate.SharedKeys.v26989, maskMove39), (EN.Certificate.SharedKeys.v27069, maskMove40), (EN.Certificate.SharedKeys.v30490, maskMove13), (EN.Certificate.SharedKeys.v30538, maskMove14), (EN.Certificate.SharedKeys.v30981, maskMove15), (EN.Certificate.SharedKeys.v31038, maskMove16), (EN.Certificate.SharedKeys.v28438, maskMove41), (EN.Certificate.SharedKeys.v28548, maskMove42), (EN.Certificate.SharedKeys.v29088, maskMove43), (EN.Certificate.SharedKeys.v29220, maskMove44), (EN.Certificate.SharedKeys.v31380, maskMove21), (EN.Certificate.SharedKeys.v31426, maskMove22), (EN.Certificate.SharedKeys.v31736, maskMove23), (EN.Certificate.SharedKeys.v31790, maskMove24), (EN.Certificate.SharedKeys.v33313, maskMove45), (EN.Certificate.SharedKeys.v33351, maskMove46), (EN.Certificate.SharedKeys.v33417, maskMove47), (EN.Certificate.SharedKeys.v33495, maskMove48), (EN.Certificate.SharedKeys.v33561, maskMove29), (EN.Certificate.SharedKeys.v33639, maskMove30), (EN.Certificate.SharedKeys.v33717, maskMove31), (EN.Certificate.SharedKeys.v33808, maskMove32)]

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
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-7562243) 67108864, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06244, maskMove0), (EN.Certificate.SharedKeys.v21808, maskMove49), (EN.Certificate.SharedKeys.v22193, maskMove50), (EN.Certificate.SharedKeys.v24216, maskMove51), (EN.Certificate.SharedKeys.v24329, maskMove52), (EN.Certificate.SharedKeys.v24761, maskMove9), (EN.Certificate.SharedKeys.v25872, maskMove10), (EN.Certificate.SharedKeys.v26602, maskMove11), (EN.Certificate.SharedKeys.v26845, maskMove12), (EN.Certificate.SharedKeys.v26075, maskMove37), (EN.Certificate.SharedKeys.v26295, maskMove38), (EN.Certificate.SharedKeys.v26989, maskMove39), (EN.Certificate.SharedKeys.v27069, maskMove40), (EN.Certificate.SharedKeys.v30490, maskMove13), (EN.Certificate.SharedKeys.v30538, maskMove14), (EN.Certificate.SharedKeys.v30981, maskMove15), (EN.Certificate.SharedKeys.v31038, maskMove16), (EN.Certificate.SharedKeys.v32135, maskMove53), (EN.Certificate.SharedKeys.v32172, maskMove54), (EN.Certificate.SharedKeys.v32595, maskMove55), (EN.Certificate.SharedKeys.v32661, maskMove56), (EN.Certificate.SharedKeys.v33093, maskMove25), (EN.Certificate.SharedKeys.v33135, maskMove26), (EN.Certificate.SharedKeys.v33204, maskMove27), (EN.Certificate.SharedKeys.v33282, maskMove28), (EN.Certificate.SharedKeys.v33313, maskMove45), (EN.Certificate.SharedKeys.v33351, maskMove46), (EN.Certificate.SharedKeys.v33417, maskMove47), (EN.Certificate.SharedKeys.v33495, maskMove48), (EN.Certificate.SharedKeys.v33561, maskMove29), (EN.Certificate.SharedKeys.v33639, maskMove30), (EN.Certificate.SharedKeys.v33717, maskMove31), (EN.Certificate.SharedKeys.v33808, maskMove32)]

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
  replayPatternAt 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-16284149) 67108864, #[(⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06243, maskMove0), (EN.Certificate.SharedKeys.v24692, maskMove57), (EN.Certificate.SharedKeys.v25168, maskMove58), (EN.Certificate.SharedKeys.v24911, maskMove59), (EN.Certificate.SharedKeys.v25377, maskMove60), (EN.Certificate.SharedKeys.v27477, maskMove17), (EN.Certificate.SharedKeys.v28327, maskMove18), (EN.Certificate.SharedKeys.v27841, maskMove19), (EN.Certificate.SharedKeys.v29019, maskMove20), (EN.Certificate.SharedKeys.v28438, maskMove41), (EN.Certificate.SharedKeys.v28548, maskMove42), (EN.Certificate.SharedKeys.v29088, maskMove43), (EN.Certificate.SharedKeys.v29220, maskMove44), (EN.Certificate.SharedKeys.v31380, maskMove21), (EN.Certificate.SharedKeys.v31426, maskMove22), (EN.Certificate.SharedKeys.v31736, maskMove23), (EN.Certificate.SharedKeys.v31790, maskMove24), (EN.Certificate.SharedKeys.v32135, maskMove53), (EN.Certificate.SharedKeys.v32172, maskMove54), (EN.Certificate.SharedKeys.v32595, maskMove55), (EN.Certificate.SharedKeys.v32661, maskMove56), (EN.Certificate.SharedKeys.v33093, maskMove25), (EN.Certificate.SharedKeys.v33135, maskMove26), (EN.Certificate.SharedKeys.v33204, maskMove27), (EN.Certificate.SharedKeys.v33282, maskMove28), (EN.Certificate.SharedKeys.v33313, maskMove45), (EN.Certificate.SharedKeys.v33351, maskMove46), (EN.Certificate.SharedKeys.v33417, maskMove47), (EN.Certificate.SharedKeys.v33495, maskMove48), (EN.Certificate.SharedKeys.v33561, maskMove29), (EN.Certificate.SharedKeys.v33639, maskMove30), (EN.Certificate.SharedKeys.v33717, maskMove31), (EN.Certificate.SharedKeys.v33808, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1681465) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02646, maskMove61), (EN.Certificate.SharedKeys.v06255, maskMove62), (EN.Certificate.SharedKeys.v09629, maskMove63), (EN.Certificate.SharedKeys.v07839, maskMove64), (EN.Certificate.SharedKeys.v10639, maskMove65), (EN.Certificate.SharedKeys.v12552, maskMove66), (EN.Certificate.SharedKeys.v12890, maskMove67), (EN.Certificate.SharedKeys.v12969, maskMove68), (EN.Certificate.SharedKeys.v13731, maskMove69), (EN.Certificate.SharedKeys.v10299, maskMove70), (EN.Certificate.SharedKeys.v13504, maskMove71), (EN.Certificate.SharedKeys.v11221, maskMove72), (EN.Certificate.SharedKeys.v13997, maskMove73), (EN.Certificate.SharedKeys.v14660, maskMove74), (EN.Certificate.SharedKeys.v14788, maskMove75), (EN.Certificate.SharedKeys.v14865, maskMove76), (EN.Certificate.SharedKeys.v15078, maskMove77)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (462255) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02653, maskMove61), (EN.Certificate.SharedKeys.v05655, maskMove78), (EN.Certificate.SharedKeys.v07657, maskMove79), (EN.Certificate.SharedKeys.v09716, maskMove80), (EN.Certificate.SharedKeys.v10539, maskMove81), (EN.Certificate.SharedKeys.v07839, maskMove64), (EN.Certificate.SharedKeys.v10639, maskMove65), (EN.Certificate.SharedKeys.v12969, maskMove68), (EN.Certificate.SharedKeys.v13731, maskMove69), (EN.Certificate.SharedKeys.v09999, maskMove82), (EN.Certificate.SharedKeys.v13069, maskMove83), (EN.Certificate.SharedKeys.v13527, maskMove84), (EN.Certificate.SharedKeys.v13902, maskMove85), (EN.Certificate.SharedKeys.v11221, maskMove72), (EN.Certificate.SharedKeys.v13997, maskMove73), (EN.Certificate.SharedKeys.v14865, maskMove76), (EN.Certificate.SharedKeys.v15078, maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (234825) 33554432, #[(⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02658, maskMove61), (EN.Certificate.SharedKeys.v05549, maskMove86), (EN.Certificate.SharedKeys.v07657, maskMove79), (EN.Certificate.SharedKeys.v07757, maskMove87), (EN.Certificate.SharedKeys.v10539, maskMove81), (EN.Certificate.SharedKeys.v09629, maskMove63), (EN.Certificate.SharedKeys.v10639, maskMove65), (EN.Certificate.SharedKeys.v12890, maskMove67), (EN.Certificate.SharedKeys.v13731, maskMove69), (EN.Certificate.SharedKeys.v09815, maskMove88), (EN.Certificate.SharedKeys.v13069, maskMove83), (EN.Certificate.SharedKeys.v11090, maskMove89), (EN.Certificate.SharedKeys.v13902, maskMove85), (EN.Certificate.SharedKeys.v13504, maskMove71), (EN.Certificate.SharedKeys.v13997, maskMove73), (EN.Certificate.SharedKeys.v14788, maskMove75), (EN.Certificate.SharedKeys.v15078, maskMove77)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (149023) 33554432, #[(⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02645, maskMove61), (EN.Certificate.SharedKeys.v08255, maskMove90), (EN.Certificate.SharedKeys.v09815, maskMove88), (EN.Certificate.SharedKeys.v09999, maskMove82), (EN.Certificate.SharedKeys.v13069, maskMove83), (EN.Certificate.SharedKeys.v10367, maskMove91), (EN.Certificate.SharedKeys.v11090, maskMove89), (EN.Certificate.SharedKeys.v13527, maskMove84), (EN.Certificate.SharedKeys.v13902, maskMove85), (EN.Certificate.SharedKeys.v10299, maskMove70), (EN.Certificate.SharedKeys.v13504, maskMove71), (EN.Certificate.SharedKeys.v11221, maskMove72), (EN.Certificate.SharedKeys.v13997, maskMove73), (EN.Certificate.SharedKeys.v14660, maskMove74), (EN.Certificate.SharedKeys.v14788, maskMove75), (EN.Certificate.SharedKeys.v14865, maskMove76), (EN.Certificate.SharedKeys.v15078, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (406595) 33554432, #[(⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02649, maskMove61), (EN.Certificate.SharedKeys.v06370, maskMove92), (EN.Certificate.SharedKeys.v07757, maskMove87), (EN.Certificate.SharedKeys.v09716, maskMove80), (EN.Certificate.SharedKeys.v10539, maskMove81), (EN.Certificate.SharedKeys.v12552, maskMove66), (EN.Certificate.SharedKeys.v12890, maskMove67), (EN.Certificate.SharedKeys.v12969, maskMove68), (EN.Certificate.SharedKeys.v13731, maskMove69), (EN.Certificate.SharedKeys.v10367, maskMove91), (EN.Certificate.SharedKeys.v11090, maskMove89), (EN.Certificate.SharedKeys.v13527, maskMove84), (EN.Certificate.SharedKeys.v13902, maskMove85), (EN.Certificate.SharedKeys.v14660, maskMove74), (EN.Certificate.SharedKeys.v14788, maskMove75), (EN.Certificate.SharedKeys.v14865, maskMove76), (EN.Certificate.SharedKeys.v15078, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-512995) 8388608, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06255, maskMove0), (EN.Certificate.SharedKeys.v16556, maskMove93), (EN.Certificate.SharedKeys.v17327, maskMove94), (EN.Certificate.SharedKeys.v18638, maskMove2), (EN.Certificate.SharedKeys.v19614, maskMove4), (EN.Certificate.SharedKeys.v18713, maskMove95), (EN.Certificate.SharedKeys.v19734, maskMove36), (EN.Certificate.SharedKeys.v22962, maskMove6), (EN.Certificate.SharedKeys.v23337, maskMove8), (EN.Certificate.SharedKeys.v22197, maskMove50), (EN.Certificate.SharedKeys.v24331, maskMove52), (EN.Certificate.SharedKeys.v25871, maskMove10), (EN.Certificate.SharedKeys.v26848, maskMove12), (EN.Certificate.SharedKeys.v26296, maskMove96), (EN.Certificate.SharedKeys.v27072, maskMove40), (EN.Certificate.SharedKeys.v30539, maskMove14), (EN.Certificate.SharedKeys.v31039, maskMove16), (EN.Certificate.SharedKeys.v25170, maskMove58), (EN.Certificate.SharedKeys.v25379, maskMove60), (EN.Certificate.SharedKeys.v28330, maskMove18), (EN.Certificate.SharedKeys.v29022, maskMove20), (EN.Certificate.SharedKeys.v28551, maskMove42), (EN.Certificate.SharedKeys.v29223, maskMove44), (EN.Certificate.SharedKeys.v31427, maskMove22), (EN.Certificate.SharedKeys.v31791, maskMove24), (EN.Certificate.SharedKeys.v32173, maskMove54), (EN.Certificate.SharedKeys.v32662, maskMove56), (EN.Certificate.SharedKeys.v33136, maskMove26), (EN.Certificate.SharedKeys.v33283, maskMove28), (EN.Certificate.SharedKeys.v33352, maskMove46), (EN.Certificate.SharedKeys.v33496, maskMove48), (EN.Certificate.SharedKeys.v33640, maskMove30), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (243881) 33554432, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06254, maskMove0), (EN.Certificate.SharedKeys.v16962, maskMove97), (EN.Certificate.SharedKeys.v17327, maskMove94), (EN.Certificate.SharedKeys.v19441, maskMove3), (EN.Certificate.SharedKeys.v19614, maskMove4), (EN.Certificate.SharedKeys.v19512, maskMove35), (EN.Certificate.SharedKeys.v19734, maskMove36), (EN.Certificate.SharedKeys.v23247, maskMove7), (EN.Certificate.SharedKeys.v23337, maskMove8), (EN.Certificate.SharedKeys.v24219, maskMove51), (EN.Certificate.SharedKeys.v24331, maskMove52), (EN.Certificate.SharedKeys.v26605, maskMove11), (EN.Certificate.SharedKeys.v26848, maskMove12), (EN.Certificate.SharedKeys.v26992, maskMove39), (EN.Certificate.SharedKeys.v27072, maskMove40), (EN.Certificate.SharedKeys.v30982, maskMove15), (EN.Certificate.SharedKeys.v31039, maskMove16), (EN.Certificate.SharedKeys.v24919, maskMove59), (EN.Certificate.SharedKeys.v25379, maskMove60), (EN.Certificate.SharedKeys.v27851, maskMove19), (EN.Certificate.SharedKeys.v29022, maskMove20), (EN.Certificate.SharedKeys.v29091, maskMove43), (EN.Certificate.SharedKeys.v29223, maskMove44), (EN.Certificate.SharedKeys.v31737, maskMove23), (EN.Certificate.SharedKeys.v31791, maskMove24), (EN.Certificate.SharedKeys.v32596, maskMove55), (EN.Certificate.SharedKeys.v32662, maskMove56), (EN.Certificate.SharedKeys.v33205, maskMove27), (EN.Certificate.SharedKeys.v33283, maskMove28), (EN.Certificate.SharedKeys.v33418, maskMove47), (EN.Certificate.SharedKeys.v33496, maskMove48), (EN.Certificate.SharedKeys.v33718, maskMove31), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (901177) 67108864, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06253, maskMove0), (EN.Certificate.SharedKeys.v18021, maskMove1), (EN.Certificate.SharedKeys.v18638, maskMove2), (EN.Certificate.SharedKeys.v19441, maskMove3), (EN.Certificate.SharedKeys.v19614, maskMove4), (EN.Certificate.SharedKeys.v22715, maskMove5), (EN.Certificate.SharedKeys.v22962, maskMove6), (EN.Certificate.SharedKeys.v23247, maskMove7), (EN.Certificate.SharedKeys.v23337, maskMove8), (EN.Certificate.SharedKeys.v24758, maskMove9), (EN.Certificate.SharedKeys.v25871, maskMove10), (EN.Certificate.SharedKeys.v26605, maskMove11), (EN.Certificate.SharedKeys.v26848, maskMove12), (EN.Certificate.SharedKeys.v30491, maskMove13), (EN.Certificate.SharedKeys.v30539, maskMove14), (EN.Certificate.SharedKeys.v30982, maskMove15), (EN.Certificate.SharedKeys.v31039, maskMove16), (EN.Certificate.SharedKeys.v27476, maskMove17), (EN.Certificate.SharedKeys.v28330, maskMove18), (EN.Certificate.SharedKeys.v27851, maskMove19), (EN.Certificate.SharedKeys.v29022, maskMove20), (EN.Certificate.SharedKeys.v31381, maskMove21), (EN.Certificate.SharedKeys.v31427, maskMove22), (EN.Certificate.SharedKeys.v31737, maskMove23), (EN.Certificate.SharedKeys.v31791, maskMove24), (EN.Certificate.SharedKeys.v33094, maskMove25), (EN.Certificate.SharedKeys.v33136, maskMove26), (EN.Certificate.SharedKeys.v33205, maskMove27), (EN.Certificate.SharedKeys.v33283, maskMove28), (EN.Certificate.SharedKeys.v33562, maskMove29), (EN.Certificate.SharedKeys.v33640, maskMove30), (EN.Certificate.SharedKeys.v33718, maskMove31), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1734711) 67108864, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06252, maskMove0), (EN.Certificate.SharedKeys.v18435, maskMove33), (EN.Certificate.SharedKeys.v18713, maskMove95), (EN.Certificate.SharedKeys.v19512, maskMove35), (EN.Certificate.SharedKeys.v19734, maskMove36), (EN.Certificate.SharedKeys.v22715, maskMove5), (EN.Certificate.SharedKeys.v22962, maskMove6), (EN.Certificate.SharedKeys.v23247, maskMove7), (EN.Certificate.SharedKeys.v23337, maskMove8), (EN.Certificate.SharedKeys.v26074, maskMove37), (EN.Certificate.SharedKeys.v26296, maskMove96), (EN.Certificate.SharedKeys.v26992, maskMove39), (EN.Certificate.SharedKeys.v27072, maskMove40), (EN.Certificate.SharedKeys.v30491, maskMove13), (EN.Certificate.SharedKeys.v30539, maskMove14), (EN.Certificate.SharedKeys.v30982, maskMove15), (EN.Certificate.SharedKeys.v31039, maskMove16), (EN.Certificate.SharedKeys.v28441, maskMove41), (EN.Certificate.SharedKeys.v28551, maskMove42), (EN.Certificate.SharedKeys.v29091, maskMove43), (EN.Certificate.SharedKeys.v29223, maskMove44), (EN.Certificate.SharedKeys.v31381, maskMove21), (EN.Certificate.SharedKeys.v31427, maskMove22), (EN.Certificate.SharedKeys.v31737, maskMove23), (EN.Certificate.SharedKeys.v31791, maskMove24), (EN.Certificate.SharedKeys.v33314, maskMove45), (EN.Certificate.SharedKeys.v33352, maskMove46), (EN.Certificate.SharedKeys.v33418, maskMove47), (EN.Certificate.SharedKeys.v33496, maskMove48), (EN.Certificate.SharedKeys.v33562, maskMove29), (EN.Certificate.SharedKeys.v33640, maskMove30), (EN.Certificate.SharedKeys.v33718, maskMove31), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (99123) 33554432, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06251, maskMove0), (EN.Certificate.SharedKeys.v21812, maskMove49), (EN.Certificate.SharedKeys.v22197, maskMove50), (EN.Certificate.SharedKeys.v24219, maskMove51), (EN.Certificate.SharedKeys.v24331, maskMove52), (EN.Certificate.SharedKeys.v24758, maskMove9), (EN.Certificate.SharedKeys.v25871, maskMove10), (EN.Certificate.SharedKeys.v26605, maskMove11), (EN.Certificate.SharedKeys.v26848, maskMove12), (EN.Certificate.SharedKeys.v26074, maskMove37), (EN.Certificate.SharedKeys.v26296, maskMove96), (EN.Certificate.SharedKeys.v26992, maskMove39), (EN.Certificate.SharedKeys.v27072, maskMove40), (EN.Certificate.SharedKeys.v30491, maskMove13), (EN.Certificate.SharedKeys.v30539, maskMove14), (EN.Certificate.SharedKeys.v30982, maskMove15), (EN.Certificate.SharedKeys.v31039, maskMove16), (EN.Certificate.SharedKeys.v32136, maskMove98), (EN.Certificate.SharedKeys.v32173, maskMove54), (EN.Certificate.SharedKeys.v32596, maskMove55), (EN.Certificate.SharedKeys.v32662, maskMove56), (EN.Certificate.SharedKeys.v33094, maskMove25), (EN.Certificate.SharedKeys.v33136, maskMove26), (EN.Certificate.SharedKeys.v33205, maskMove27), (EN.Certificate.SharedKeys.v33283, maskMove28), (EN.Certificate.SharedKeys.v33314, maskMove45), (EN.Certificate.SharedKeys.v33352, maskMove46), (EN.Certificate.SharedKeys.v33418, maskMove47), (EN.Certificate.SharedKeys.v33496, maskMove48), (EN.Certificate.SharedKeys.v33562, maskMove29), (EN.Certificate.SharedKeys.v33640, maskMove30), (EN.Certificate.SharedKeys.v33718, maskMove31), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-890037) 33554432, #[(⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06250, maskMove0), (EN.Certificate.SharedKeys.v24704, maskMove57), (EN.Certificate.SharedKeys.v25170, maskMove58), (EN.Certificate.SharedKeys.v24919, maskMove59), (EN.Certificate.SharedKeys.v25379, maskMove60), (EN.Certificate.SharedKeys.v27476, maskMove17), (EN.Certificate.SharedKeys.v28330, maskMove18), (EN.Certificate.SharedKeys.v27851, maskMove19), (EN.Certificate.SharedKeys.v29022, maskMove20), (EN.Certificate.SharedKeys.v28441, maskMove41), (EN.Certificate.SharedKeys.v28551, maskMove42), (EN.Certificate.SharedKeys.v29091, maskMove43), (EN.Certificate.SharedKeys.v29223, maskMove44), (EN.Certificate.SharedKeys.v31381, maskMove21), (EN.Certificate.SharedKeys.v31427, maskMove22), (EN.Certificate.SharedKeys.v31737, maskMove23), (EN.Certificate.SharedKeys.v31791, maskMove24), (EN.Certificate.SharedKeys.v32136, maskMove98), (EN.Certificate.SharedKeys.v32173, maskMove54), (EN.Certificate.SharedKeys.v32596, maskMove55), (EN.Certificate.SharedKeys.v32662, maskMove56), (EN.Certificate.SharedKeys.v33094, maskMove25), (EN.Certificate.SharedKeys.v33136, maskMove26), (EN.Certificate.SharedKeys.v33205, maskMove27), (EN.Certificate.SharedKeys.v33283, maskMove28), (EN.Certificate.SharedKeys.v33314, maskMove45), (EN.Certificate.SharedKeys.v33352, maskMove46), (EN.Certificate.SharedKeys.v33418, maskMove47), (EN.Certificate.SharedKeys.v33496, maskMove48), (EN.Certificate.SharedKeys.v33562, maskMove29), (EN.Certificate.SharedKeys.v33640, maskMove30), (EN.Certificate.SharedKeys.v33718, maskMove31), (EN.Certificate.SharedKeys.v33809, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-64791) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02777, maskMove61), (EN.Certificate.SharedKeys.v06262, maskMove62), (EN.Certificate.SharedKeys.v09711, maskMove63), (EN.Certificate.SharedKeys.v07846, maskMove64), (EN.Certificate.SharedKeys.v10723, maskMove65), (EN.Certificate.SharedKeys.v12520, maskMove99), (EN.Certificate.SharedKeys.v13007, maskMove67), (EN.Certificate.SharedKeys.v13008, maskMove68), (EN.Certificate.SharedKeys.v13823, maskMove69), (EN.Certificate.SharedKeys.v10313, maskMove70), (EN.Certificate.SharedKeys.v13572, maskMove71), (EN.Certificate.SharedKeys.v11234, maskMove72), (EN.Certificate.SharedKeys.v14010, maskMove73), (EN.Certificate.SharedKeys.v14652, maskMove100), (EN.Certificate.SharedKeys.v14870, maskMove75), (EN.Certificate.SharedKeys.v14873, maskMove101), (EN.Certificate.SharedKeys.v15123, maskMove77)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07120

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
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-266427) 16777216, #[(⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02781, maskMove0), (EN.Certificate.SharedKeys.v05683, maskMove1), (EN.Certificate.SharedKeys.v07709, maskMove2), (EN.Certificate.SharedKeys.v09709, maskMove3), (EN.Certificate.SharedKeys.v10721, maskMove4), (EN.Certificate.SharedKeys.v07846, maskMove5), (EN.Certificate.SharedKeys.v10723, maskMove6), (EN.Certificate.SharedKeys.v13008, maskMove7), (EN.Certificate.SharedKeys.v13823, maskMove8), (EN.Certificate.SharedKeys.v10048, maskMove9), (EN.Certificate.SharedKeys.v13128, maskMove10), (EN.Certificate.SharedKeys.v13567, maskMove11), (EN.Certificate.SharedKeys.v14007, maskMove12), (EN.Certificate.SharedKeys.v11234, maskMove13), (EN.Certificate.SharedKeys.v14010, maskMove14), (EN.Certificate.SharedKeys.v14873, maskMove15), (EN.Certificate.SharedKeys.v15123, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (590975) 33554432, #[(⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02782, maskMove17), (EN.Certificate.SharedKeys.v05682, maskMove18), (EN.Certificate.SharedKeys.v07709, maskMove2), (EN.Certificate.SharedKeys.v07843, maskMove19), (EN.Certificate.SharedKeys.v10721, maskMove4), (EN.Certificate.SharedKeys.v09711, maskMove20), (EN.Certificate.SharedKeys.v10723, maskMove6), (EN.Certificate.SharedKeys.v13007, maskMove21), (EN.Certificate.SharedKeys.v13823, maskMove8), (EN.Certificate.SharedKeys.v10046, maskMove22), (EN.Certificate.SharedKeys.v13128, maskMove10), (EN.Certificate.SharedKeys.v11231, maskMove23), (EN.Certificate.SharedKeys.v14007, maskMove12), (EN.Certificate.SharedKeys.v13572, maskMove24), (EN.Certificate.SharedKeys.v14010, maskMove14), (EN.Certificate.SharedKeys.v14870, maskMove25), (EN.Certificate.SharedKeys.v15123, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-311311) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02776, maskMove0), (EN.Certificate.SharedKeys.v08334, maskMove26), (EN.Certificate.SharedKeys.v10046, maskMove22), (EN.Certificate.SharedKeys.v10048, maskMove9), (EN.Certificate.SharedKeys.v13128, maskMove10), (EN.Certificate.SharedKeys.v10309, maskMove27), (EN.Certificate.SharedKeys.v11231, maskMove23), (EN.Certificate.SharedKeys.v13567, maskMove11), (EN.Certificate.SharedKeys.v14007, maskMove12), (EN.Certificate.SharedKeys.v10313, maskMove28), (EN.Certificate.SharedKeys.v13572, maskMove24), (EN.Certificate.SharedKeys.v11234, maskMove13), (EN.Certificate.SharedKeys.v14010, maskMove14), (EN.Certificate.SharedKeys.v14652, maskMove29), (EN.Certificate.SharedKeys.v14870, maskMove25), (EN.Certificate.SharedKeys.v14873, maskMove15), (EN.Certificate.SharedKeys.v15123, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2284443) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02778, maskMove0), (EN.Certificate.SharedKeys.v06258, maskMove30), (EN.Certificate.SharedKeys.v07843, maskMove19), (EN.Certificate.SharedKeys.v09709, maskMove3), (EN.Certificate.SharedKeys.v10721, maskMove4), (EN.Certificate.SharedKeys.v12520, maskMove31), (EN.Certificate.SharedKeys.v13007, maskMove21), (EN.Certificate.SharedKeys.v13008, maskMove7), (EN.Certificate.SharedKeys.v13823, maskMove8), (EN.Certificate.SharedKeys.v10309, maskMove27), (EN.Certificate.SharedKeys.v11231, maskMove23), (EN.Certificate.SharedKeys.v13567, maskMove11), (EN.Certificate.SharedKeys.v14007, maskMove12), (EN.Certificate.SharedKeys.v14652, maskMove29), (EN.Certificate.SharedKeys.v14870, maskMove25), (EN.Certificate.SharedKeys.v14873, maskMove15), (EN.Certificate.SharedKeys.v15123, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-331601) 16777216, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06262, maskMove32), (EN.Certificate.SharedKeys.v16557, maskMove33), (EN.Certificate.SharedKeys.v17328, maskMove34), (EN.Certificate.SharedKeys.v18642, maskMove35), (EN.Certificate.SharedKeys.v19624, maskMove36), (EN.Certificate.SharedKeys.v18715, maskMove37), (EN.Certificate.SharedKeys.v19736, maskMove38), (EN.Certificate.SharedKeys.v22974, maskMove39), (EN.Certificate.SharedKeys.v23339, maskMove40), (EN.Certificate.SharedKeys.v22181, maskMove41), (EN.Certificate.SharedKeys.v24333, maskMove42), (EN.Certificate.SharedKeys.v25875, maskMove43), (EN.Certificate.SharedKeys.v26860, maskMove44), (EN.Certificate.SharedKeys.v26282, maskMove45), (EN.Certificate.SharedKeys.v27073, maskMove46), (EN.Certificate.SharedKeys.v30540, maskMove47), (EN.Certificate.SharedKeys.v31040, maskMove48), (EN.Certificate.SharedKeys.v25171, maskMove49), (EN.Certificate.SharedKeys.v25386, maskMove50), (EN.Certificate.SharedKeys.v28339, maskMove51), (EN.Certificate.SharedKeys.v29030, maskMove52), (EN.Certificate.SharedKeys.v28560, maskMove53), (EN.Certificate.SharedKeys.v29233, maskMove54), (EN.Certificate.SharedKeys.v31428, maskMove55), (EN.Certificate.SharedKeys.v31792, maskMove56), (EN.Certificate.SharedKeys.v32174, maskMove57), (EN.Certificate.SharedKeys.v32663, maskMove58), (EN.Certificate.SharedKeys.v33137, maskMove59), (EN.Certificate.SharedKeys.v33284, maskMove60), (EN.Certificate.SharedKeys.v33353, maskMove61), (EN.Certificate.SharedKeys.v33497, maskMove62), (EN.Certificate.SharedKeys.v33641, maskMove63), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1946831) 33554432, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06261, maskMove32), (EN.Certificate.SharedKeys.v16963, maskMove65), (EN.Certificate.SharedKeys.v17328, maskMove34), (EN.Certificate.SharedKeys.v19442, maskMove66), (EN.Certificate.SharedKeys.v19624, maskMove36), (EN.Certificate.SharedKeys.v19514, maskMove67), (EN.Certificate.SharedKeys.v19736, maskMove38), (EN.Certificate.SharedKeys.v23249, maskMove68), (EN.Certificate.SharedKeys.v23339, maskMove40), (EN.Certificate.SharedKeys.v24212, maskMove69), (EN.Certificate.SharedKeys.v24333, maskMove42), (EN.Certificate.SharedKeys.v26607, maskMove70), (EN.Certificate.SharedKeys.v26860, maskMove44), (EN.Certificate.SharedKeys.v26983, maskMove71), (EN.Certificate.SharedKeys.v27073, maskMove46), (EN.Certificate.SharedKeys.v30983, maskMove72), (EN.Certificate.SharedKeys.v31040, maskMove48), (EN.Certificate.SharedKeys.v24925, maskMove73), (EN.Certificate.SharedKeys.v25386, maskMove50), (EN.Certificate.SharedKeys.v27858, maskMove74), (EN.Certificate.SharedKeys.v29030, maskMove52), (EN.Certificate.SharedKeys.v29101, maskMove75), (EN.Certificate.SharedKeys.v29233, maskMove54), (EN.Certificate.SharedKeys.v31738, maskMove76), (EN.Certificate.SharedKeys.v31792, maskMove56), (EN.Certificate.SharedKeys.v32597, maskMove77), (EN.Certificate.SharedKeys.v32663, maskMove58), (EN.Certificate.SharedKeys.v33206, maskMove78), (EN.Certificate.SharedKeys.v33284, maskMove60), (EN.Certificate.SharedKeys.v33419, maskMove79), (EN.Certificate.SharedKeys.v33497, maskMove62), (EN.Certificate.SharedKeys.v33719, maskMove80), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1728019) 33554432, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06260, maskMove32), (EN.Certificate.SharedKeys.v18045, maskMove81), (EN.Certificate.SharedKeys.v18642, maskMove35), (EN.Certificate.SharedKeys.v19442, maskMove66), (EN.Certificate.SharedKeys.v19624, maskMove36), (EN.Certificate.SharedKeys.v22718, maskMove82), (EN.Certificate.SharedKeys.v22974, maskMove39), (EN.Certificate.SharedKeys.v23249, maskMove68), (EN.Certificate.SharedKeys.v23339, maskMove40), (EN.Certificate.SharedKeys.v24786, maskMove83), (EN.Certificate.SharedKeys.v25875, maskMove43), (EN.Certificate.SharedKeys.v26607, maskMove70), (EN.Certificate.SharedKeys.v26860, maskMove44), (EN.Certificate.SharedKeys.v30492, maskMove84), (EN.Certificate.SharedKeys.v30540, maskMove47), (EN.Certificate.SharedKeys.v30983, maskMove72), (EN.Certificate.SharedKeys.v31040, maskMove48), (EN.Certificate.SharedKeys.v27509, maskMove85), (EN.Certificate.SharedKeys.v28339, maskMove51), (EN.Certificate.SharedKeys.v27858, maskMove74), (EN.Certificate.SharedKeys.v29030, maskMove52), (EN.Certificate.SharedKeys.v31382, maskMove86), (EN.Certificate.SharedKeys.v31428, maskMove55), (EN.Certificate.SharedKeys.v31738, maskMove76), (EN.Certificate.SharedKeys.v31792, maskMove56), (EN.Certificate.SharedKeys.v33095, maskMove87), (EN.Certificate.SharedKeys.v33137, maskMove59), (EN.Certificate.SharedKeys.v33206, maskMove78), (EN.Certificate.SharedKeys.v33284, maskMove60), (EN.Certificate.SharedKeys.v33563, maskMove88), (EN.Certificate.SharedKeys.v33641, maskMove63), (EN.Certificate.SharedKeys.v33719, maskMove80), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1798569) 67108864, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06259, maskMove32), (EN.Certificate.SharedKeys.v18439, maskMove89), (EN.Certificate.SharedKeys.v18715, maskMove37), (EN.Certificate.SharedKeys.v19514, maskMove67), (EN.Certificate.SharedKeys.v19736, maskMove38), (EN.Certificate.SharedKeys.v22718, maskMove82), (EN.Certificate.SharedKeys.v22974, maskMove39), (EN.Certificate.SharedKeys.v23249, maskMove68), (EN.Certificate.SharedKeys.v23339, maskMove40), (EN.Certificate.SharedKeys.v26061, maskMove90), (EN.Certificate.SharedKeys.v26282, maskMove45), (EN.Certificate.SharedKeys.v26983, maskMove71), (EN.Certificate.SharedKeys.v27073, maskMove46), (EN.Certificate.SharedKeys.v30492, maskMove84), (EN.Certificate.SharedKeys.v30540, maskMove47), (EN.Certificate.SharedKeys.v30983, maskMove72), (EN.Certificate.SharedKeys.v31040, maskMove48), (EN.Certificate.SharedKeys.v28450, maskMove91), (EN.Certificate.SharedKeys.v28560, maskMove53), (EN.Certificate.SharedKeys.v29101, maskMove75), (EN.Certificate.SharedKeys.v29233, maskMove54), (EN.Certificate.SharedKeys.v31382, maskMove86), (EN.Certificate.SharedKeys.v31428, maskMove55), (EN.Certificate.SharedKeys.v31738, maskMove76), (EN.Certificate.SharedKeys.v31792, maskMove56), (EN.Certificate.SharedKeys.v33315, maskMove92), (EN.Certificate.SharedKeys.v33353, maskMove61), (EN.Certificate.SharedKeys.v33419, maskMove79), (EN.Certificate.SharedKeys.v33497, maskMove62), (EN.Certificate.SharedKeys.v33563, maskMove88), (EN.Certificate.SharedKeys.v33641, maskMove63), (EN.Certificate.SharedKeys.v33719, maskMove80), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-459785) 8388608, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06258, maskMove32), (EN.Certificate.SharedKeys.v21801, maskMove93), (EN.Certificate.SharedKeys.v22181, maskMove41), (EN.Certificate.SharedKeys.v24212, maskMove69), (EN.Certificate.SharedKeys.v24333, maskMove42), (EN.Certificate.SharedKeys.v24786, maskMove83), (EN.Certificate.SharedKeys.v25875, maskMove43), (EN.Certificate.SharedKeys.v26607, maskMove70), (EN.Certificate.SharedKeys.v26860, maskMove44), (EN.Certificate.SharedKeys.v26061, maskMove90), (EN.Certificate.SharedKeys.v26282, maskMove45), (EN.Certificate.SharedKeys.v26983, maskMove71), (EN.Certificate.SharedKeys.v27073, maskMove46), (EN.Certificate.SharedKeys.v30492, maskMove84), (EN.Certificate.SharedKeys.v30540, maskMove47), (EN.Certificate.SharedKeys.v30983, maskMove72), (EN.Certificate.SharedKeys.v31040, maskMove48), (EN.Certificate.SharedKeys.v32137, maskMove94), (EN.Certificate.SharedKeys.v32174, maskMove57), (EN.Certificate.SharedKeys.v32597, maskMove77), (EN.Certificate.SharedKeys.v32663, maskMove58), (EN.Certificate.SharedKeys.v33095, maskMove87), (EN.Certificate.SharedKeys.v33137, maskMove59), (EN.Certificate.SharedKeys.v33206, maskMove78), (EN.Certificate.SharedKeys.v33284, maskMove60), (EN.Certificate.SharedKeys.v33315, maskMove92), (EN.Certificate.SharedKeys.v33353, maskMove61), (EN.Certificate.SharedKeys.v33419, maskMove79), (EN.Certificate.SharedKeys.v33497, maskMove62), (EN.Certificate.SharedKeys.v33563, maskMove88), (EN.Certificate.SharedKeys.v33641, maskMove63), (EN.Certificate.SharedKeys.v33719, maskMove80), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-323327) 4194304, #[(⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06257, maskMove32), (EN.Certificate.SharedKeys.v24705, maskMove95), (EN.Certificate.SharedKeys.v25171, maskMove49), (EN.Certificate.SharedKeys.v24925, maskMove73), (EN.Certificate.SharedKeys.v25386, maskMove50), (EN.Certificate.SharedKeys.v27509, maskMove85), (EN.Certificate.SharedKeys.v28339, maskMove51), (EN.Certificate.SharedKeys.v27858, maskMove74), (EN.Certificate.SharedKeys.v29030, maskMove52), (EN.Certificate.SharedKeys.v28450, maskMove91), (EN.Certificate.SharedKeys.v28560, maskMove53), (EN.Certificate.SharedKeys.v29101, maskMove75), (EN.Certificate.SharedKeys.v29233, maskMove54), (EN.Certificate.SharedKeys.v31382, maskMove86), (EN.Certificate.SharedKeys.v31428, maskMove55), (EN.Certificate.SharedKeys.v31738, maskMove76), (EN.Certificate.SharedKeys.v31792, maskMove56), (EN.Certificate.SharedKeys.v32137, maskMove94), (EN.Certificate.SharedKeys.v32174, maskMove57), (EN.Certificate.SharedKeys.v32597, maskMove77), (EN.Certificate.SharedKeys.v32663, maskMove58), (EN.Certificate.SharedKeys.v33095, maskMove87), (EN.Certificate.SharedKeys.v33137, maskMove59), (EN.Certificate.SharedKeys.v33206, maskMove78), (EN.Certificate.SharedKeys.v33284, maskMove60), (EN.Certificate.SharedKeys.v33315, maskMove92), (EN.Certificate.SharedKeys.v33353, maskMove61), (EN.Certificate.SharedKeys.v33419, maskMove79), (EN.Certificate.SharedKeys.v33497, maskMove62), (EN.Certificate.SharedKeys.v33563, maskMove88), (EN.Certificate.SharedKeys.v33641, maskMove63), (EN.Certificate.SharedKeys.v33719, maskMove80), (EN.Certificate.SharedKeys.v33810, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3469295) 67108864, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06269, maskMove32), (EN.Certificate.SharedKeys.v16558, maskMove33), (EN.Certificate.SharedKeys.v17330, maskMove34), (EN.Certificate.SharedKeys.v18644, maskMove35), (EN.Certificate.SharedKeys.v19625, maskMove36), (EN.Certificate.SharedKeys.v18717, maskMove37), (EN.Certificate.SharedKeys.v19737, maskMove38), (EN.Certificate.SharedKeys.v22975, maskMove39), (EN.Certificate.SharedKeys.v23340, maskMove40), (EN.Certificate.SharedKeys.v22184, maskMove41), (EN.Certificate.SharedKeys.v24335, maskMove42), (EN.Certificate.SharedKeys.v25877, maskMove43), (EN.Certificate.SharedKeys.v26861, maskMove44), (EN.Certificate.SharedKeys.v26285, maskMove45), (EN.Certificate.SharedKeys.v27074, maskMove46), (EN.Certificate.SharedKeys.v30541, maskMove47), (EN.Certificate.SharedKeys.v31041, maskMove48), (EN.Certificate.SharedKeys.v25158, maskMove49), (EN.Certificate.SharedKeys.v25381, maskMove50), (EN.Certificate.SharedKeys.v28332, maskMove51), (EN.Certificate.SharedKeys.v29024, maskMove52), (EN.Certificate.SharedKeys.v28553, maskMove53), (EN.Certificate.SharedKeys.v29225, maskMove54), (EN.Certificate.SharedKeys.v31429, maskMove55), (EN.Certificate.SharedKeys.v31793, maskMove56), (EN.Certificate.SharedKeys.v32175, maskMove57), (EN.Certificate.SharedKeys.v32664, maskMove58), (EN.Certificate.SharedKeys.v33138, maskMove59), (EN.Certificate.SharedKeys.v33285, maskMove60), (EN.Certificate.SharedKeys.v33354, maskMove61), (EN.Certificate.SharedKeys.v33498, maskMove62), (EN.Certificate.SharedKeys.v33642, maskMove63), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-120509) 67108864, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06268, maskMove32), (EN.Certificate.SharedKeys.v16964, maskMove65), (EN.Certificate.SharedKeys.v17330, maskMove34), (EN.Certificate.SharedKeys.v19443, maskMove66), (EN.Certificate.SharedKeys.v19625, maskMove36), (EN.Certificate.SharedKeys.v19515, maskMove67), (EN.Certificate.SharedKeys.v19737, maskMove38), (EN.Certificate.SharedKeys.v23250, maskMove68), (EN.Certificate.SharedKeys.v23340, maskMove40), (EN.Certificate.SharedKeys.v24214, maskMove69), (EN.Certificate.SharedKeys.v24335, maskMove42), (EN.Certificate.SharedKeys.v26608, maskMove70), (EN.Certificate.SharedKeys.v26861, maskMove44), (EN.Certificate.SharedKeys.v26985, maskMove71), (EN.Certificate.SharedKeys.v27074, maskMove46), (EN.Certificate.SharedKeys.v30984, maskMove72), (EN.Certificate.SharedKeys.v31041, maskMove48), (EN.Certificate.SharedKeys.v24922, maskMove73), (EN.Certificate.SharedKeys.v25381, maskMove50), (EN.Certificate.SharedKeys.v27854, maskMove74), (EN.Certificate.SharedKeys.v29024, maskMove52), (EN.Certificate.SharedKeys.v29093, maskMove75), (EN.Certificate.SharedKeys.v29225, maskMove54), (EN.Certificate.SharedKeys.v31739, maskMove96), (EN.Certificate.SharedKeys.v31793, maskMove56), (EN.Certificate.SharedKeys.v32598, maskMove77), (EN.Certificate.SharedKeys.v32664, maskMove58), (EN.Certificate.SharedKeys.v33207, maskMove78), (EN.Certificate.SharedKeys.v33285, maskMove60), (EN.Certificate.SharedKeys.v33420, maskMove79), (EN.Certificate.SharedKeys.v33498, maskMove62), (EN.Certificate.SharedKeys.v33720, maskMove80), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3138617) 67108864, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06267, maskMove32), (EN.Certificate.SharedKeys.v18046, maskMove81), (EN.Certificate.SharedKeys.v18644, maskMove35), (EN.Certificate.SharedKeys.v19443, maskMove66), (EN.Certificate.SharedKeys.v19625, maskMove36), (EN.Certificate.SharedKeys.v22719, maskMove82), (EN.Certificate.SharedKeys.v22975, maskMove39), (EN.Certificate.SharedKeys.v23250, maskMove68), (EN.Certificate.SharedKeys.v23340, maskMove40), (EN.Certificate.SharedKeys.v24789, maskMove83), (EN.Certificate.SharedKeys.v25877, maskMove43), (EN.Certificate.SharedKeys.v26608, maskMove70), (EN.Certificate.SharedKeys.v26861, maskMove44), (EN.Certificate.SharedKeys.v30493, maskMove84), (EN.Certificate.SharedKeys.v30541, maskMove47), (EN.Certificate.SharedKeys.v30984, maskMove72), (EN.Certificate.SharedKeys.v31041, maskMove48), (EN.Certificate.SharedKeys.v27506, maskMove85), (EN.Certificate.SharedKeys.v28332, maskMove51), (EN.Certificate.SharedKeys.v27854, maskMove74), (EN.Certificate.SharedKeys.v29024, maskMove52), (EN.Certificate.SharedKeys.v31383, maskMove97), (EN.Certificate.SharedKeys.v31429, maskMove55), (EN.Certificate.SharedKeys.v31739, maskMove96), (EN.Certificate.SharedKeys.v31793, maskMove56), (EN.Certificate.SharedKeys.v33096, maskMove87), (EN.Certificate.SharedKeys.v33138, maskMove59), (EN.Certificate.SharedKeys.v33207, maskMove78), (EN.Certificate.SharedKeys.v33285, maskMove60), (EN.Certificate.SharedKeys.v33564, maskMove88), (EN.Certificate.SharedKeys.v33642, maskMove63), (EN.Certificate.SharedKeys.v33720, maskMove80), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (692109) 67108864, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06266, maskMove32), (EN.Certificate.SharedKeys.v18440, maskMove89), (EN.Certificate.SharedKeys.v18717, maskMove37), (EN.Certificate.SharedKeys.v19515, maskMove67), (EN.Certificate.SharedKeys.v19737, maskMove38), (EN.Certificate.SharedKeys.v22719, maskMove82), (EN.Certificate.SharedKeys.v22975, maskMove39), (EN.Certificate.SharedKeys.v23250, maskMove68), (EN.Certificate.SharedKeys.v23340, maskMove40), (EN.Certificate.SharedKeys.v26063, maskMove90), (EN.Certificate.SharedKeys.v26285, maskMove45), (EN.Certificate.SharedKeys.v26985, maskMove71), (EN.Certificate.SharedKeys.v27074, maskMove46), (EN.Certificate.SharedKeys.v30493, maskMove84), (EN.Certificate.SharedKeys.v30541, maskMove47), (EN.Certificate.SharedKeys.v30984, maskMove72), (EN.Certificate.SharedKeys.v31041, maskMove48), (EN.Certificate.SharedKeys.v28443, maskMove91), (EN.Certificate.SharedKeys.v28553, maskMove53), (EN.Certificate.SharedKeys.v29093, maskMove75), (EN.Certificate.SharedKeys.v29225, maskMove54), (EN.Certificate.SharedKeys.v31383, maskMove97), (EN.Certificate.SharedKeys.v31429, maskMove55), (EN.Certificate.SharedKeys.v31739, maskMove96), (EN.Certificate.SharedKeys.v31793, maskMove56), (EN.Certificate.SharedKeys.v33316, maskMove92), (EN.Certificate.SharedKeys.v33354, maskMove61), (EN.Certificate.SharedKeys.v33420, maskMove79), (EN.Certificate.SharedKeys.v33498, maskMove62), (EN.Certificate.SharedKeys.v33564, maskMove88), (EN.Certificate.SharedKeys.v33642, maskMove63), (EN.Certificate.SharedKeys.v33720, maskMove80), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-406209) 8388608, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06265, maskMove32), (EN.Certificate.SharedKeys.v21803, maskMove93), (EN.Certificate.SharedKeys.v22184, maskMove41), (EN.Certificate.SharedKeys.v24214, maskMove69), (EN.Certificate.SharedKeys.v24335, maskMove42), (EN.Certificate.SharedKeys.v24789, maskMove83), (EN.Certificate.SharedKeys.v25877, maskMove43), (EN.Certificate.SharedKeys.v26608, maskMove70), (EN.Certificate.SharedKeys.v26861, maskMove44), (EN.Certificate.SharedKeys.v26063, maskMove90), (EN.Certificate.SharedKeys.v26285, maskMove45), (EN.Certificate.SharedKeys.v26985, maskMove71), (EN.Certificate.SharedKeys.v27074, maskMove46), (EN.Certificate.SharedKeys.v30493, maskMove84), (EN.Certificate.SharedKeys.v30541, maskMove47), (EN.Certificate.SharedKeys.v30984, maskMove72), (EN.Certificate.SharedKeys.v31041, maskMove48), (EN.Certificate.SharedKeys.v32138, maskMove98), (EN.Certificate.SharedKeys.v32175, maskMove57), (EN.Certificate.SharedKeys.v32598, maskMove77), (EN.Certificate.SharedKeys.v32664, maskMove58), (EN.Certificate.SharedKeys.v33096, maskMove87), (EN.Certificate.SharedKeys.v33138, maskMove59), (EN.Certificate.SharedKeys.v33207, maskMove78), (EN.Certificate.SharedKeys.v33285, maskMove60), (EN.Certificate.SharedKeys.v33316, maskMove92), (EN.Certificate.SharedKeys.v33354, maskMove61), (EN.Certificate.SharedKeys.v33420, maskMove79), (EN.Certificate.SharedKeys.v33498, maskMove62), (EN.Certificate.SharedKeys.v33564, maskMove88), (EN.Certificate.SharedKeys.v33642, maskMove63), (EN.Certificate.SharedKeys.v33720, maskMove80), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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
  replayPatternAt 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2863411) 33554432, #[(⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06264, maskMove32), (EN.Certificate.SharedKeys.v24698, maskMove95), (EN.Certificate.SharedKeys.v25158, maskMove49), (EN.Certificate.SharedKeys.v24922, maskMove73), (EN.Certificate.SharedKeys.v25381, maskMove50), (EN.Certificate.SharedKeys.v27506, maskMove85), (EN.Certificate.SharedKeys.v28332, maskMove51), (EN.Certificate.SharedKeys.v27854, maskMove74), (EN.Certificate.SharedKeys.v29024, maskMove52), (EN.Certificate.SharedKeys.v28443, maskMove91), (EN.Certificate.SharedKeys.v28553, maskMove53), (EN.Certificate.SharedKeys.v29093, maskMove75), (EN.Certificate.SharedKeys.v29225, maskMove54), (EN.Certificate.SharedKeys.v31383, maskMove97), (EN.Certificate.SharedKeys.v31429, maskMove55), (EN.Certificate.SharedKeys.v31739, maskMove96), (EN.Certificate.SharedKeys.v31793, maskMove56), (EN.Certificate.SharedKeys.v32138, maskMove98), (EN.Certificate.SharedKeys.v32175, maskMove57), (EN.Certificate.SharedKeys.v32598, maskMove77), (EN.Certificate.SharedKeys.v32664, maskMove58), (EN.Certificate.SharedKeys.v33096, maskMove87), (EN.Certificate.SharedKeys.v33138, maskMove59), (EN.Certificate.SharedKeys.v33207, maskMove78), (EN.Certificate.SharedKeys.v33285, maskMove60), (EN.Certificate.SharedKeys.v33316, maskMove92), (EN.Certificate.SharedKeys.v33354, maskMove61), (EN.Certificate.SharedKeys.v33420, maskMove79), (EN.Certificate.SharedKeys.v33498, maskMove62), (EN.Certificate.SharedKeys.v33564, maskMove88), (EN.Certificate.SharedKeys.v33642, maskMove63), (EN.Certificate.SharedKeys.v33720, maskMove80), (EN.Certificate.SharedKeys.v33811, maskMove64)]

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

end EN.Certificate.ReplayDegreeRows.Rows07120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07136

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
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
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
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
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
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3551283) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02612, maskMove0), (EN.Certificate.SharedKeys.v06276, maskMove1), (EN.Certificate.SharedKeys.v09656, maskMove2), (EN.Certificate.SharedKeys.v07741, maskMove3), (EN.Certificate.SharedKeys.v10471, maskMove4), (EN.Certificate.SharedKeys.v12537, maskMove5), (EN.Certificate.SharedKeys.v12864, maskMove6), (EN.Certificate.SharedKeys.v12865, maskMove7), (EN.Certificate.SharedKeys.v13658, maskMove8), (EN.Certificate.SharedKeys.v10346, maskMove9), (EN.Certificate.SharedKeys.v13496, maskMove10), (EN.Certificate.SharedKeys.v11154, maskMove11), (EN.Certificate.SharedKeys.v13872, maskMove12), (EN.Certificate.SharedKeys.v14676, maskMove13), (EN.Certificate.SharedKeys.v14767, maskMove14), (EN.Certificate.SharedKeys.v14770, maskMove15), (EN.Certificate.SharedKeys.v15066, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-516097) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02616, maskMove0), (EN.Certificate.SharedKeys.v05536, maskMove17), (EN.Certificate.SharedKeys.v07646, maskMove18), (EN.Certificate.SharedKeys.v09655, maskMove19), (EN.Certificate.SharedKeys.v10469, maskMove20), (EN.Certificate.SharedKeys.v07741, maskMove3), (EN.Certificate.SharedKeys.v10471, maskMove4), (EN.Certificate.SharedKeys.v12865, maskMove7), (EN.Certificate.SharedKeys.v13658, maskMove8), (EN.Certificate.SharedKeys.v09901, maskMove21), (EN.Certificate.SharedKeys.v13048, maskMove22), (EN.Certificate.SharedKeys.v13492, maskMove23), (EN.Certificate.SharedKeys.v13868, maskMove24), (EN.Certificate.SharedKeys.v11154, maskMove11), (EN.Certificate.SharedKeys.v13872, maskMove12), (EN.Certificate.SharedKeys.v14770, maskMove15), (EN.Certificate.SharedKeys.v15066, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (349723) 33554432, #[(⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02617, maskMove25), (EN.Certificate.SharedKeys.v05535, maskMove26), (EN.Certificate.SharedKeys.v07646, maskMove18), (EN.Certificate.SharedKeys.v07738, maskMove27), (EN.Certificate.SharedKeys.v10469, maskMove20), (EN.Certificate.SharedKeys.v09656, maskMove2), (EN.Certificate.SharedKeys.v10471, maskMove4), (EN.Certificate.SharedKeys.v12864, maskMove6), (EN.Certificate.SharedKeys.v13658, maskMove8), (EN.Certificate.SharedKeys.v09899, maskMove28), (EN.Certificate.SharedKeys.v13048, maskMove22), (EN.Certificate.SharedKeys.v11150, maskMove29), (EN.Certificate.SharedKeys.v13868, maskMove24), (EN.Certificate.SharedKeys.v13496, maskMove10), (EN.Certificate.SharedKeys.v13872, maskMove12), (EN.Certificate.SharedKeys.v14767, maskMove14), (EN.Certificate.SharedKeys.v15066, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-940571) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02611, maskMove0), (EN.Certificate.SharedKeys.v08310, maskMove30), (EN.Certificate.SharedKeys.v09899, maskMove28), (EN.Certificate.SharedKeys.v09901, maskMove21), (EN.Certificate.SharedKeys.v13048, maskMove22), (EN.Certificate.SharedKeys.v10342, maskMove31), (EN.Certificate.SharedKeys.v11150, maskMove29), (EN.Certificate.SharedKeys.v13492, maskMove23), (EN.Certificate.SharedKeys.v13868, maskMove24), (EN.Certificate.SharedKeys.v10346, maskMove9), (EN.Certificate.SharedKeys.v13496, maskMove10), (EN.Certificate.SharedKeys.v11154, maskMove11), (EN.Certificate.SharedKeys.v13872, maskMove12), (EN.Certificate.SharedKeys.v14676, maskMove13), (EN.Certificate.SharedKeys.v14767, maskMove14), (EN.Certificate.SharedKeys.v14770, maskMove15), (EN.Certificate.SharedKeys.v15066, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (180033) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02613, maskMove0), (EN.Certificate.SharedKeys.v06272, maskMove32), (EN.Certificate.SharedKeys.v07738, maskMove27), (EN.Certificate.SharedKeys.v09655, maskMove19), (EN.Certificate.SharedKeys.v10469, maskMove20), (EN.Certificate.SharedKeys.v12537, maskMove5), (EN.Certificate.SharedKeys.v12864, maskMove6), (EN.Certificate.SharedKeys.v12865, maskMove7), (EN.Certificate.SharedKeys.v13658, maskMove8), (EN.Certificate.SharedKeys.v10342, maskMove31), (EN.Certificate.SharedKeys.v11150, maskMove29), (EN.Certificate.SharedKeys.v13492, maskMove23), (EN.Certificate.SharedKeys.v13868, maskMove24), (EN.Certificate.SharedKeys.v14676, maskMove13), (EN.Certificate.SharedKeys.v14767, maskMove14), (EN.Certificate.SharedKeys.v14770, maskMove15), (EN.Certificate.SharedKeys.v15066, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-13126281) 67108864, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06276, maskMove33), (EN.Certificate.SharedKeys.v16559, maskMove34), (EN.Certificate.SharedKeys.v17331, maskMove35), (EN.Certificate.SharedKeys.v18645, maskMove36), (EN.Certificate.SharedKeys.v19626, maskMove37), (EN.Certificate.SharedKeys.v18721, maskMove38), (EN.Certificate.SharedKeys.v19739, maskMove39), (EN.Certificate.SharedKeys.v22976, maskMove40), (EN.Certificate.SharedKeys.v23341, maskMove41), (EN.Certificate.SharedKeys.v22187, maskMove42), (EN.Certificate.SharedKeys.v24336, maskMove43), (EN.Certificate.SharedKeys.v25878, maskMove44), (EN.Certificate.SharedKeys.v26862, maskMove45), (EN.Certificate.SharedKeys.v26290, maskMove46), (EN.Certificate.SharedKeys.v27077, maskMove47), (EN.Certificate.SharedKeys.v30545, maskMove48), (EN.Certificate.SharedKeys.v31046, maskMove49), (EN.Certificate.SharedKeys.v25172, maskMove50), (EN.Certificate.SharedKeys.v25369, maskMove51), (EN.Certificate.SharedKeys.v28340, maskMove52), (EN.Certificate.SharedKeys.v29010, maskMove53), (EN.Certificate.SharedKeys.v28562, maskMove54), (EN.Certificate.SharedKeys.v29236, maskMove55), (EN.Certificate.SharedKeys.v31433, maskMove56), (EN.Certificate.SharedKeys.v31798, maskMove57), (EN.Certificate.SharedKeys.v32178, maskMove58), (EN.Certificate.SharedKeys.v32668, maskMove59), (EN.Certificate.SharedKeys.v33141, maskMove60), (EN.Certificate.SharedKeys.v33286, maskMove61), (EN.Certificate.SharedKeys.v33358, maskMove62), (EN.Certificate.SharedKeys.v33499, maskMove63), (EN.Certificate.SharedKeys.v33643, maskMove64), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-153081) 16777216, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06275, maskMove33), (EN.Certificate.SharedKeys.v16938, maskMove66), (EN.Certificate.SharedKeys.v17331, maskMove35), (EN.Certificate.SharedKeys.v19444, maskMove67), (EN.Certificate.SharedKeys.v19626, maskMove37), (EN.Certificate.SharedKeys.v19517, maskMove68), (EN.Certificate.SharedKeys.v19739, maskMove39), (EN.Certificate.SharedKeys.v23251, maskMove69), (EN.Certificate.SharedKeys.v23341, maskMove41), (EN.Certificate.SharedKeys.v24216, maskMove70), (EN.Certificate.SharedKeys.v24336, maskMove43), (EN.Certificate.SharedKeys.v26609, maskMove71), (EN.Certificate.SharedKeys.v26862, maskMove45), (EN.Certificate.SharedKeys.v26989, maskMove72), (EN.Certificate.SharedKeys.v27077, maskMove47), (EN.Certificate.SharedKeys.v30986, maskMove73), (EN.Certificate.SharedKeys.v31046, maskMove49), (EN.Certificate.SharedKeys.v24892, maskMove74), (EN.Certificate.SharedKeys.v25369, maskMove51), (EN.Certificate.SharedKeys.v27819, maskMove75), (EN.Certificate.SharedKeys.v29010, maskMove53), (EN.Certificate.SharedKeys.v29104, maskMove76), (EN.Certificate.SharedKeys.v29236, maskMove55), (EN.Certificate.SharedKeys.v31744, maskMove77), (EN.Certificate.SharedKeys.v31798, maskMove57), (EN.Certificate.SharedKeys.v32602, maskMove78), (EN.Certificate.SharedKeys.v32668, maskMove59), (EN.Certificate.SharedKeys.v33208, maskMove79), (EN.Certificate.SharedKeys.v33286, maskMove61), (EN.Certificate.SharedKeys.v33421, maskMove80), (EN.Certificate.SharedKeys.v33499, maskMove63), (EN.Certificate.SharedKeys.v33721, maskMove81), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3619633) 67108864, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06274, maskMove33), (EN.Certificate.SharedKeys.v18030, maskMove82), (EN.Certificate.SharedKeys.v18645, maskMove36), (EN.Certificate.SharedKeys.v19444, maskMove67), (EN.Certificate.SharedKeys.v19626, maskMove37), (EN.Certificate.SharedKeys.v22720, maskMove83), (EN.Certificate.SharedKeys.v22976, maskMove40), (EN.Certificate.SharedKeys.v23251, maskMove69), (EN.Certificate.SharedKeys.v23341, maskMove41), (EN.Certificate.SharedKeys.v24768, maskMove84), (EN.Certificate.SharedKeys.v25878, maskMove44), (EN.Certificate.SharedKeys.v26609, maskMove71), (EN.Certificate.SharedKeys.v26862, maskMove45), (EN.Certificate.SharedKeys.v30494, maskMove85), (EN.Certificate.SharedKeys.v30545, maskMove48), (EN.Certificate.SharedKeys.v30986, maskMove73), (EN.Certificate.SharedKeys.v31046, maskMove49), (EN.Certificate.SharedKeys.v27473, maskMove86), (EN.Certificate.SharedKeys.v28340, maskMove52), (EN.Certificate.SharedKeys.v27819, maskMove75), (EN.Certificate.SharedKeys.v29010, maskMove53), (EN.Certificate.SharedKeys.v31387, maskMove87), (EN.Certificate.SharedKeys.v31433, maskMove56), (EN.Certificate.SharedKeys.v31744, maskMove77), (EN.Certificate.SharedKeys.v31798, maskMove57), (EN.Certificate.SharedKeys.v33099, maskMove88), (EN.Certificate.SharedKeys.v33141, maskMove60), (EN.Certificate.SharedKeys.v33208, maskMove79), (EN.Certificate.SharedKeys.v33286, maskMove61), (EN.Certificate.SharedKeys.v33565, maskMove89), (EN.Certificate.SharedKeys.v33643, maskMove64), (EN.Certificate.SharedKeys.v33721, maskMove81), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (2220521) 67108864, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06273, maskMove33), (EN.Certificate.SharedKeys.v18444, maskMove90), (EN.Certificate.SharedKeys.v18721, maskMove38), (EN.Certificate.SharedKeys.v19517, maskMove68), (EN.Certificate.SharedKeys.v19739, maskMove39), (EN.Certificate.SharedKeys.v22720, maskMove83), (EN.Certificate.SharedKeys.v22976, maskMove40), (EN.Certificate.SharedKeys.v23251, maskMove69), (EN.Certificate.SharedKeys.v23341, maskMove41), (EN.Certificate.SharedKeys.v26068, maskMove91), (EN.Certificate.SharedKeys.v26290, maskMove46), (EN.Certificate.SharedKeys.v26989, maskMove72), (EN.Certificate.SharedKeys.v27077, maskMove47), (EN.Certificate.SharedKeys.v30494, maskMove85), (EN.Certificate.SharedKeys.v30545, maskMove48), (EN.Certificate.SharedKeys.v30986, maskMove73), (EN.Certificate.SharedKeys.v31046, maskMove49), (EN.Certificate.SharedKeys.v28452, maskMove92), (EN.Certificate.SharedKeys.v28562, maskMove54), (EN.Certificate.SharedKeys.v29104, maskMove76), (EN.Certificate.SharedKeys.v29236, maskMove55), (EN.Certificate.SharedKeys.v31387, maskMove87), (EN.Certificate.SharedKeys.v31433, maskMove56), (EN.Certificate.SharedKeys.v31744, maskMove77), (EN.Certificate.SharedKeys.v31798, maskMove57), (EN.Certificate.SharedKeys.v33320, maskMove93), (EN.Certificate.SharedKeys.v33358, maskMove62), (EN.Certificate.SharedKeys.v33421, maskMove80), (EN.Certificate.SharedKeys.v33499, maskMove63), (EN.Certificate.SharedKeys.v33565, maskMove89), (EN.Certificate.SharedKeys.v33643, maskMove64), (EN.Certificate.SharedKeys.v33721, maskMove81), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2384415) 33554432, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06272, maskMove33), (EN.Certificate.SharedKeys.v21804, maskMove94), (EN.Certificate.SharedKeys.v22187, maskMove42), (EN.Certificate.SharedKeys.v24216, maskMove70), (EN.Certificate.SharedKeys.v24336, maskMove43), (EN.Certificate.SharedKeys.v24768, maskMove84), (EN.Certificate.SharedKeys.v25878, maskMove44), (EN.Certificate.SharedKeys.v26609, maskMove71), (EN.Certificate.SharedKeys.v26862, maskMove45), (EN.Certificate.SharedKeys.v26068, maskMove91), (EN.Certificate.SharedKeys.v26290, maskMove46), (EN.Certificate.SharedKeys.v26989, maskMove72), (EN.Certificate.SharedKeys.v27077, maskMove47), (EN.Certificate.SharedKeys.v30494, maskMove85), (EN.Certificate.SharedKeys.v30545, maskMove48), (EN.Certificate.SharedKeys.v30986, maskMove73), (EN.Certificate.SharedKeys.v31046, maskMove49), (EN.Certificate.SharedKeys.v32140, maskMove95), (EN.Certificate.SharedKeys.v32178, maskMove58), (EN.Certificate.SharedKeys.v32602, maskMove78), (EN.Certificate.SharedKeys.v32668, maskMove59), (EN.Certificate.SharedKeys.v33099, maskMove88), (EN.Certificate.SharedKeys.v33141, maskMove60), (EN.Certificate.SharedKeys.v33208, maskMove79), (EN.Certificate.SharedKeys.v33286, maskMove61), (EN.Certificate.SharedKeys.v33320, maskMove93), (EN.Certificate.SharedKeys.v33358, maskMove62), (EN.Certificate.SharedKeys.v33421, maskMove80), (EN.Certificate.SharedKeys.v33499, maskMove63), (EN.Certificate.SharedKeys.v33565, maskMove89), (EN.Certificate.SharedKeys.v33643, maskMove64), (EN.Certificate.SharedKeys.v33721, maskMove81), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2880359) 67108864, #[(⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06271, maskMove33), (EN.Certificate.SharedKeys.v24680, maskMove96), (EN.Certificate.SharedKeys.v25172, maskMove50), (EN.Certificate.SharedKeys.v24892, maskMove74), (EN.Certificate.SharedKeys.v25369, maskMove51), (EN.Certificate.SharedKeys.v27473, maskMove86), (EN.Certificate.SharedKeys.v28340, maskMove52), (EN.Certificate.SharedKeys.v27819, maskMove75), (EN.Certificate.SharedKeys.v29010, maskMove53), (EN.Certificate.SharedKeys.v28452, maskMove92), (EN.Certificate.SharedKeys.v28562, maskMove54), (EN.Certificate.SharedKeys.v29104, maskMove76), (EN.Certificate.SharedKeys.v29236, maskMove55), (EN.Certificate.SharedKeys.v31387, maskMove87), (EN.Certificate.SharedKeys.v31433, maskMove56), (EN.Certificate.SharedKeys.v31744, maskMove77), (EN.Certificate.SharedKeys.v31798, maskMove57), (EN.Certificate.SharedKeys.v32140, maskMove95), (EN.Certificate.SharedKeys.v32178, maskMove58), (EN.Certificate.SharedKeys.v32602, maskMove78), (EN.Certificate.SharedKeys.v32668, maskMove59), (EN.Certificate.SharedKeys.v33099, maskMove88), (EN.Certificate.SharedKeys.v33141, maskMove60), (EN.Certificate.SharedKeys.v33208, maskMove79), (EN.Certificate.SharedKeys.v33286, maskMove61), (EN.Certificate.SharedKeys.v33320, maskMove93), (EN.Certificate.SharedKeys.v33358, maskMove62), (EN.Certificate.SharedKeys.v33421, maskMove80), (EN.Certificate.SharedKeys.v33499, maskMove63), (EN.Certificate.SharedKeys.v33565, maskMove89), (EN.Certificate.SharedKeys.v33643, maskMove64), (EN.Certificate.SharedKeys.v33721, maskMove81), (EN.Certificate.SharedKeys.v33812, maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4649319) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02760, maskMove0), (EN.Certificate.SharedKeys.v06283, maskMove32), (EN.Certificate.SharedKeys.v07773, maskMove27), (EN.Certificate.SharedKeys.v09730, maskMove97), (EN.Certificate.SharedKeys.v10618, maskMove20), (EN.Certificate.SharedKeys.v12544, maskMove98), (EN.Certificate.SharedKeys.v12951, maskMove6), (EN.Certificate.SharedKeys.v12994, maskMove7), (EN.Certificate.SharedKeys.v13798, maskMove8), (EN.Certificate.SharedKeys.v10325, maskMove31), (EN.Certificate.SharedKeys.v11106, maskMove29), (EN.Certificate.SharedKeys.v13543, maskMove23), (EN.Certificate.SharedKeys.v13918, maskMove24), (EN.Certificate.SharedKeys.v14669, maskMove99), (EN.Certificate.SharedKeys.v14816, maskMove14), (EN.Certificate.SharedKeys.v14877, maskMove15), (EN.Certificate.SharedKeys.v15117, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-965985) 33554432, #[(⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02769, maskMove0), (EN.Certificate.SharedKeys.v05613, maskMove26), (EN.Certificate.SharedKeys.v07704, maskMove18), (EN.Certificate.SharedKeys.v07773, maskMove27), (EN.Certificate.SharedKeys.v10618, maskMove20), (EN.Certificate.SharedKeys.v09681, maskMove100), (EN.Certificate.SharedKeys.v10700, maskMove4), (EN.Certificate.SharedKeys.v12951, maskMove6), (EN.Certificate.SharedKeys.v13798, maskMove8), (EN.Certificate.SharedKeys.v09852, maskMove28), (EN.Certificate.SharedKeys.v13087, maskMove22), (EN.Certificate.SharedKeys.v11106, maskMove29), (EN.Certificate.SharedKeys.v13918, maskMove24), (EN.Certificate.SharedKeys.v13579, maskMove101), (EN.Certificate.SharedKeys.v14019, maskMove12), (EN.Certificate.SharedKeys.v14816, maskMove14), (EN.Certificate.SharedKeys.v15117, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-9909) 262144, #[(⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02764, maskMove0), (EN.Certificate.SharedKeys.v05675, maskMove17), (EN.Certificate.SharedKeys.v07704, maskMove18), (EN.Certificate.SharedKeys.v09730, maskMove97), (EN.Certificate.SharedKeys.v10618, maskMove20), (EN.Certificate.SharedKeys.v07856, maskMove3), (EN.Certificate.SharedKeys.v10700, maskMove4), (EN.Certificate.SharedKeys.v12994, maskMove7), (EN.Certificate.SharedKeys.v13798, maskMove8), (EN.Certificate.SharedKeys.v10004, maskMove21), (EN.Certificate.SharedKeys.v13087, maskMove22), (EN.Certificate.SharedKeys.v13543, maskMove23), (EN.Certificate.SharedKeys.v13918, maskMove24), (EN.Certificate.SharedKeys.v11237, maskMove11), (EN.Certificate.SharedKeys.v14019, maskMove12), (EN.Certificate.SharedKeys.v14877, maskMove15), (EN.Certificate.SharedKeys.v15117, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2760269) 67108864, #[(⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02758, maskMove0), (EN.Certificate.SharedKeys.v08271, maskMove30), (EN.Certificate.SharedKeys.v09852, maskMove28), (EN.Certificate.SharedKeys.v10004, maskMove21), (EN.Certificate.SharedKeys.v13087, maskMove22), (EN.Certificate.SharedKeys.v10325, maskMove31), (EN.Certificate.SharedKeys.v11106, maskMove29), (EN.Certificate.SharedKeys.v13543, maskMove23), (EN.Certificate.SharedKeys.v13918, maskMove24), (EN.Certificate.SharedKeys.v10328, maskMove9), (EN.Certificate.SharedKeys.v13579, maskMove101), (EN.Certificate.SharedKeys.v11237, maskMove11), (EN.Certificate.SharedKeys.v14019, maskMove12), (EN.Certificate.SharedKeys.v14669, maskMove99), (EN.Certificate.SharedKeys.v14816, maskMove14), (EN.Certificate.SharedKeys.v14877, maskMove15), (EN.Certificate.SharedKeys.v15117, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1221459) 33554432, #[(⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02759, maskMove0), (EN.Certificate.SharedKeys.v06293, maskMove1), (EN.Certificate.SharedKeys.v09681, maskMove100), (EN.Certificate.SharedKeys.v07856, maskMove3), (EN.Certificate.SharedKeys.v10700, maskMove4), (EN.Certificate.SharedKeys.v12544, maskMove98), (EN.Certificate.SharedKeys.v12951, maskMove6), (EN.Certificate.SharedKeys.v12994, maskMove7), (EN.Certificate.SharedKeys.v13798, maskMove8), (EN.Certificate.SharedKeys.v10328, maskMove9), (EN.Certificate.SharedKeys.v13579, maskMove101), (EN.Certificate.SharedKeys.v11237, maskMove11), (EN.Certificate.SharedKeys.v14019, maskMove12), (EN.Certificate.SharedKeys.v14669, maskMove99), (EN.Certificate.SharedKeys.v14816, maskMove14), (EN.Certificate.SharedKeys.v14877, maskMove15), (EN.Certificate.SharedKeys.v15117, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07152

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
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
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
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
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
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  source := 150010
  destination := 39674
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
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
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
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  source := 1182202
  destination := 44474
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
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1575418
  destination := 48693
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
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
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
  source := 1722874
  destination := 48829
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
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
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
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-6172403) 67108864, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06283, maskMove0), (EN.Certificate.SharedKeys.v16560, maskMove1), (EN.Certificate.SharedKeys.v17332, maskMove2), (EN.Certificate.SharedKeys.v18648, maskMove3), (EN.Certificate.SharedKeys.v19628, maskMove4), (EN.Certificate.SharedKeys.v18718, maskMove5), (EN.Certificate.SharedKeys.v19738, maskMove6), (EN.Certificate.SharedKeys.v22977, maskMove7), (EN.Certificate.SharedKeys.v23342, maskMove8), (EN.Certificate.SharedKeys.v22188, maskMove9), (EN.Certificate.SharedKeys.v24339, maskMove10), (EN.Certificate.SharedKeys.v25882, maskMove11), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v26286, maskMove13), (EN.Certificate.SharedKeys.v27076, maskMove14), (EN.Certificate.SharedKeys.v30546, maskMove15), (EN.Certificate.SharedKeys.v31047, maskMove16), (EN.Certificate.SharedKeys.v25173, maskMove17), (EN.Certificate.SharedKeys.v25383, maskMove18), (EN.Certificate.SharedKeys.v28341, maskMove19), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v28561, maskMove21), (EN.Certificate.SharedKeys.v29235, maskMove22), (EN.Certificate.SharedKeys.v31434, maskMove23), (EN.Certificate.SharedKeys.v31799, maskMove24), (EN.Certificate.SharedKeys.v32179, maskMove25), (EN.Certificate.SharedKeys.v32669, maskMove26), (EN.Certificate.SharedKeys.v33142, maskMove27), (EN.Certificate.SharedKeys.v33287, maskMove28), (EN.Certificate.SharedKeys.v33357, maskMove29), (EN.Certificate.SharedKeys.v33500, maskMove30), (EN.Certificate.SharedKeys.v33644, maskMove31), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (171257) 33554432, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06282, maskMove0), (EN.Certificate.SharedKeys.v16945, maskMove33), (EN.Certificate.SharedKeys.v17332, maskMove2), (EN.Certificate.SharedKeys.v19445, maskMove34), (EN.Certificate.SharedKeys.v19628, maskMove4), (EN.Certificate.SharedKeys.v19516, maskMove35), (EN.Certificate.SharedKeys.v19738, maskMove6), (EN.Certificate.SharedKeys.v23252, maskMove36), (EN.Certificate.SharedKeys.v23342, maskMove8), (EN.Certificate.SharedKeys.v24217, maskMove37), (EN.Certificate.SharedKeys.v24339, maskMove10), (EN.Certificate.SharedKeys.v26612, maskMove38), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v26986, maskMove39), (EN.Certificate.SharedKeys.v27076, maskMove14), (EN.Certificate.SharedKeys.v30987, maskMove40), (EN.Certificate.SharedKeys.v31047, maskMove16), (EN.Certificate.SharedKeys.v24907, maskMove41), (EN.Certificate.SharedKeys.v25383, maskMove18), (EN.Certificate.SharedKeys.v27836, maskMove42), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v29103, maskMove43), (EN.Certificate.SharedKeys.v29235, maskMove22), (EN.Certificate.SharedKeys.v31745, maskMove44), (EN.Certificate.SharedKeys.v31799, maskMove24), (EN.Certificate.SharedKeys.v32603, maskMove45), (EN.Certificate.SharedKeys.v32669, maskMove26), (EN.Certificate.SharedKeys.v33209, maskMove46), (EN.Certificate.SharedKeys.v33287, maskMove28), (EN.Certificate.SharedKeys.v33422, maskMove47), (EN.Certificate.SharedKeys.v33500, maskMove30), (EN.Certificate.SharedKeys.v33722, maskMove48), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2976051) 67108864, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06281, maskMove0), (EN.Certificate.SharedKeys.v18048, maskMove49), (EN.Certificate.SharedKeys.v18648, maskMove3), (EN.Certificate.SharedKeys.v19445, maskMove34), (EN.Certificate.SharedKeys.v19628, maskMove4), (EN.Certificate.SharedKeys.v22721, maskMove50), (EN.Certificate.SharedKeys.v22977, maskMove7), (EN.Certificate.SharedKeys.v23252, maskMove36), (EN.Certificate.SharedKeys.v23342, maskMove8), (EN.Certificate.SharedKeys.v24790, maskMove51), (EN.Certificate.SharedKeys.v25882, maskMove11), (EN.Certificate.SharedKeys.v26612, maskMove38), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v30495, maskMove52), (EN.Certificate.SharedKeys.v30546, maskMove15), (EN.Certificate.SharedKeys.v30987, maskMove40), (EN.Certificate.SharedKeys.v31047, maskMove16), (EN.Certificate.SharedKeys.v27503, maskMove53), (EN.Certificate.SharedKeys.v28341, maskMove19), (EN.Certificate.SharedKeys.v27836, maskMove42), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v31388, maskMove54), (EN.Certificate.SharedKeys.v31434, maskMove23), (EN.Certificate.SharedKeys.v31745, maskMove44), (EN.Certificate.SharedKeys.v31799, maskMove24), (EN.Certificate.SharedKeys.v33100, maskMove55), (EN.Certificate.SharedKeys.v33142, maskMove27), (EN.Certificate.SharedKeys.v33209, maskMove46), (EN.Certificate.SharedKeys.v33287, maskMove28), (EN.Certificate.SharedKeys.v33566, maskMove56), (EN.Certificate.SharedKeys.v33644, maskMove31), (EN.Certificate.SharedKeys.v33722, maskMove48), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1224365) 16777216, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06280, maskMove0), (EN.Certificate.SharedKeys.v18441, maskMove57), (EN.Certificate.SharedKeys.v18718, maskMove5), (EN.Certificate.SharedKeys.v19516, maskMove35), (EN.Certificate.SharedKeys.v19738, maskMove6), (EN.Certificate.SharedKeys.v22721, maskMove50), (EN.Certificate.SharedKeys.v22977, maskMove7), (EN.Certificate.SharedKeys.v23252, maskMove36), (EN.Certificate.SharedKeys.v23342, maskMove8), (EN.Certificate.SharedKeys.v26064, maskMove58), (EN.Certificate.SharedKeys.v26286, maskMove13), (EN.Certificate.SharedKeys.v26986, maskMove39), (EN.Certificate.SharedKeys.v27076, maskMove14), (EN.Certificate.SharedKeys.v30495, maskMove52), (EN.Certificate.SharedKeys.v30546, maskMove15), (EN.Certificate.SharedKeys.v30987, maskMove40), (EN.Certificate.SharedKeys.v31047, maskMove16), (EN.Certificate.SharedKeys.v28451, maskMove59), (EN.Certificate.SharedKeys.v28561, maskMove21), (EN.Certificate.SharedKeys.v29103, maskMove43), (EN.Certificate.SharedKeys.v29235, maskMove22), (EN.Certificate.SharedKeys.v31388, maskMove54), (EN.Certificate.SharedKeys.v31434, maskMove23), (EN.Certificate.SharedKeys.v31745, maskMove44), (EN.Certificate.SharedKeys.v31799, maskMove24), (EN.Certificate.SharedKeys.v33319, maskMove60), (EN.Certificate.SharedKeys.v33357, maskMove29), (EN.Certificate.SharedKeys.v33422, maskMove47), (EN.Certificate.SharedKeys.v33500, maskMove30), (EN.Certificate.SharedKeys.v33566, maskMove56), (EN.Certificate.SharedKeys.v33644, maskMove31), (EN.Certificate.SharedKeys.v33722, maskMove48), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3754001) 67108864, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06279, maskMove0), (EN.Certificate.SharedKeys.v21805, maskMove61), (EN.Certificate.SharedKeys.v22188, maskMove9), (EN.Certificate.SharedKeys.v24217, maskMove37), (EN.Certificate.SharedKeys.v24339, maskMove10), (EN.Certificate.SharedKeys.v24790, maskMove51), (EN.Certificate.SharedKeys.v25882, maskMove11), (EN.Certificate.SharedKeys.v26612, maskMove38), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v26064, maskMove58), (EN.Certificate.SharedKeys.v26286, maskMove13), (EN.Certificate.SharedKeys.v26986, maskMove39), (EN.Certificate.SharedKeys.v27076, maskMove14), (EN.Certificate.SharedKeys.v30495, maskMove52), (EN.Certificate.SharedKeys.v30546, maskMove15), (EN.Certificate.SharedKeys.v30987, maskMove40), (EN.Certificate.SharedKeys.v31047, maskMove16), (EN.Certificate.SharedKeys.v32141, maskMove62), (EN.Certificate.SharedKeys.v32179, maskMove25), (EN.Certificate.SharedKeys.v32603, maskMove45), (EN.Certificate.SharedKeys.v32669, maskMove26), (EN.Certificate.SharedKeys.v33100, maskMove55), (EN.Certificate.SharedKeys.v33142, maskMove27), (EN.Certificate.SharedKeys.v33209, maskMove46), (EN.Certificate.SharedKeys.v33287, maskMove28), (EN.Certificate.SharedKeys.v33319, maskMove60), (EN.Certificate.SharedKeys.v33357, maskMove29), (EN.Certificate.SharedKeys.v33422, maskMove47), (EN.Certificate.SharedKeys.v33500, maskMove30), (EN.Certificate.SharedKeys.v33566, maskMove56), (EN.Certificate.SharedKeys.v33644, maskMove31), (EN.Certificate.SharedKeys.v33722, maskMove48), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2610595) 67108864, #[(⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06278, maskMove0), (EN.Certificate.SharedKeys.v24687, maskMove63), (EN.Certificate.SharedKeys.v25173, maskMove17), (EN.Certificate.SharedKeys.v24907, maskMove41), (EN.Certificate.SharedKeys.v25383, maskMove18), (EN.Certificate.SharedKeys.v27503, maskMove53), (EN.Certificate.SharedKeys.v28341, maskMove19), (EN.Certificate.SharedKeys.v27836, maskMove42), (EN.Certificate.SharedKeys.v29026, maskMove20), (EN.Certificate.SharedKeys.v28451, maskMove59), (EN.Certificate.SharedKeys.v28561, maskMove21), (EN.Certificate.SharedKeys.v29103, maskMove43), (EN.Certificate.SharedKeys.v29235, maskMove22), (EN.Certificate.SharedKeys.v31388, maskMove54), (EN.Certificate.SharedKeys.v31434, maskMove23), (EN.Certificate.SharedKeys.v31745, maskMove44), (EN.Certificate.SharedKeys.v31799, maskMove24), (EN.Certificate.SharedKeys.v32141, maskMove62), (EN.Certificate.SharedKeys.v32179, maskMove25), (EN.Certificate.SharedKeys.v32603, maskMove45), (EN.Certificate.SharedKeys.v32669, maskMove26), (EN.Certificate.SharedKeys.v33100, maskMove55), (EN.Certificate.SharedKeys.v33142, maskMove27), (EN.Certificate.SharedKeys.v33209, maskMove46), (EN.Certificate.SharedKeys.v33287, maskMove28), (EN.Certificate.SharedKeys.v33319, maskMove60), (EN.Certificate.SharedKeys.v33357, maskMove29), (EN.Certificate.SharedKeys.v33422, maskMove47), (EN.Certificate.SharedKeys.v33500, maskMove30), (EN.Certificate.SharedKeys.v33566, maskMove56), (EN.Certificate.SharedKeys.v33644, maskMove31), (EN.Certificate.SharedKeys.v33722, maskMove48), (EN.Certificate.SharedKeys.v33813, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-302149) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02705, maskMove64), (EN.Certificate.SharedKeys.v06290, maskMove65), (EN.Certificate.SharedKeys.v07806, maskMove66), (EN.Certificate.SharedKeys.v09723, maskMove67), (EN.Certificate.SharedKeys.v10576, maskMove68), (EN.Certificate.SharedKeys.v12526, maskMove69), (EN.Certificate.SharedKeys.v12912, maskMove70), (EN.Certificate.SharedKeys.v12975, maskMove71), (EN.Certificate.SharedKeys.v13765, maskMove72), (EN.Certificate.SharedKeys.v10353, maskMove73), (EN.Certificate.SharedKeys.v11187, maskMove74), (EN.Certificate.SharedKeys.v13577, maskMove75), (EN.Certificate.SharedKeys.v13950, maskMove76), (EN.Certificate.SharedKeys.v14662, maskMove77), (EN.Certificate.SharedKeys.v14848, maskMove78), (EN.Certificate.SharedKeys.v14863, maskMove79), (EN.Certificate.SharedKeys.v15098, maskMove80)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1386047) 33554432, #[(⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02714, maskMove64), (EN.Certificate.SharedKeys.v05578, maskMove81), (EN.Certificate.SharedKeys.v07675, maskMove82), (EN.Certificate.SharedKeys.v07806, maskMove66), (EN.Certificate.SharedKeys.v10576, maskMove68), (EN.Certificate.SharedKeys.v09641, maskMove83), (EN.Certificate.SharedKeys.v10651, maskMove84), (EN.Certificate.SharedKeys.v12912, maskMove70), (EN.Certificate.SharedKeys.v13765, maskMove72), (EN.Certificate.SharedKeys.v09943, maskMove85), (EN.Certificate.SharedKeys.v13119, maskMove86), (EN.Certificate.SharedKeys.v11187, maskMove74), (EN.Certificate.SharedKeys.v13950, maskMove76), (EN.Certificate.SharedKeys.v13473, maskMove87), (EN.Certificate.SharedKeys.v13979, maskMove88), (EN.Certificate.SharedKeys.v14848, maskMove78), (EN.Certificate.SharedKeys.v15098, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (293175) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02709, maskMove64), (EN.Certificate.SharedKeys.v05661, maskMove89), (EN.Certificate.SharedKeys.v07675, maskMove82), (EN.Certificate.SharedKeys.v09723, maskMove67), (EN.Certificate.SharedKeys.v10576, maskMove68), (EN.Certificate.SharedKeys.v07830, maskMove90), (EN.Certificate.SharedKeys.v10651, maskMove84), (EN.Certificate.SharedKeys.v12975, maskMove71), (EN.Certificate.SharedKeys.v13765, maskMove72), (EN.Certificate.SharedKeys.v10039, maskMove91), (EN.Certificate.SharedKeys.v13119, maskMove86), (EN.Certificate.SharedKeys.v13577, maskMove75), (EN.Certificate.SharedKeys.v13950, maskMove76), (EN.Certificate.SharedKeys.v11210, maskMove92), (EN.Certificate.SharedKeys.v13979, maskMove88), (EN.Certificate.SharedKeys.v14863, maskMove79), (EN.Certificate.SharedKeys.v15098, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-888023) 33554432, #[(⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02703, maskMove64), (EN.Certificate.SharedKeys.v08329, maskMove93), (EN.Certificate.SharedKeys.v09943, maskMove85), (EN.Certificate.SharedKeys.v10039, maskMove91), (EN.Certificate.SharedKeys.v13119, maskMove86), (EN.Certificate.SharedKeys.v10353, maskMove73), (EN.Certificate.SharedKeys.v11187, maskMove74), (EN.Certificate.SharedKeys.v13577, maskMove75), (EN.Certificate.SharedKeys.v13950, maskMove76), (EN.Certificate.SharedKeys.v10283, maskMove94), (EN.Certificate.SharedKeys.v13473, maskMove87), (EN.Certificate.SharedKeys.v11210, maskMove92), (EN.Certificate.SharedKeys.v13979, maskMove88), (EN.Certificate.SharedKeys.v14662, maskMove77), (EN.Certificate.SharedKeys.v14848, maskMove78), (EN.Certificate.SharedKeys.v14863, maskMove79), (EN.Certificate.SharedKeys.v15098, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (2371017) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02704, maskMove64), (EN.Certificate.SharedKeys.v06216, maskMove95), (EN.Certificate.SharedKeys.v09641, maskMove83), (EN.Certificate.SharedKeys.v07830, maskMove90), (EN.Certificate.SharedKeys.v10651, maskMove84), (EN.Certificate.SharedKeys.v12526, maskMove69), (EN.Certificate.SharedKeys.v12912, maskMove70), (EN.Certificate.SharedKeys.v12975, maskMove71), (EN.Certificate.SharedKeys.v13765, maskMove72), (EN.Certificate.SharedKeys.v10283, maskMove94), (EN.Certificate.SharedKeys.v13473, maskMove87), (EN.Certificate.SharedKeys.v11210, maskMove92), (EN.Certificate.SharedKeys.v13979, maskMove88), (EN.Certificate.SharedKeys.v14662, maskMove77), (EN.Certificate.SharedKeys.v14848, maskMove78), (EN.Certificate.SharedKeys.v14863, maskMove79), (EN.Certificate.SharedKeys.v15098, maskMove80)]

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
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5270583) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06290, maskMove0), (EN.Certificate.SharedKeys.v16561, maskMove1), (EN.Certificate.SharedKeys.v17333, maskMove2), (EN.Certificate.SharedKeys.v18649, maskMove3), (EN.Certificate.SharedKeys.v19629, maskMove4), (EN.Certificate.SharedKeys.v18722, maskMove5), (EN.Certificate.SharedKeys.v19740, maskMove6), (EN.Certificate.SharedKeys.v22978, maskMove7), (EN.Certificate.SharedKeys.v23343, maskMove8), (EN.Certificate.SharedKeys.v22185, maskMove9), (EN.Certificate.SharedKeys.v24337, maskMove10), (EN.Certificate.SharedKeys.v25881, maskMove11), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v27078, maskMove14), (EN.Certificate.SharedKeys.v30547, maskMove15), (EN.Certificate.SharedKeys.v31048, maskMove16), (EN.Certificate.SharedKeys.v25174, maskMove17), (EN.Certificate.SharedKeys.v25387, maskMove96), (EN.Certificate.SharedKeys.v28342, maskMove19), (EN.Certificate.SharedKeys.v29031, maskMove97), (EN.Certificate.SharedKeys.v28563, maskMove21), (EN.Certificate.SharedKeys.v29237, maskMove22), (EN.Certificate.SharedKeys.v31435, maskMove23), (EN.Certificate.SharedKeys.v31800, maskMove24), (EN.Certificate.SharedKeys.v32180, maskMove25), (EN.Certificate.SharedKeys.v32670, maskMove26), (EN.Certificate.SharedKeys.v33143, maskMove27), (EN.Certificate.SharedKeys.v33288, maskMove28), (EN.Certificate.SharedKeys.v33359, maskMove29), (EN.Certificate.SharedKeys.v33501, maskMove30), (EN.Certificate.SharedKeys.v33645, maskMove31), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1857949) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06289, maskMove0), (EN.Certificate.SharedKeys.v16951, maskMove33), (EN.Certificate.SharedKeys.v17333, maskMove2), (EN.Certificate.SharedKeys.v19446, maskMove34), (EN.Certificate.SharedKeys.v19629, maskMove4), (EN.Certificate.SharedKeys.v19519, maskMove35), (EN.Certificate.SharedKeys.v19740, maskMove6), (EN.Certificate.SharedKeys.v23253, maskMove36), (EN.Certificate.SharedKeys.v23343, maskMove8), (EN.Certificate.SharedKeys.v24215, maskMove37), (EN.Certificate.SharedKeys.v24337, maskMove10), (EN.Certificate.SharedKeys.v26611, maskMove38), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v26988, maskMove39), (EN.Certificate.SharedKeys.v27078, maskMove14), (EN.Certificate.SharedKeys.v30988, maskMove40), (EN.Certificate.SharedKeys.v31048, maskMove16), (EN.Certificate.SharedKeys.v24913, maskMove41), (EN.Certificate.SharedKeys.v25387, maskMove96), (EN.Certificate.SharedKeys.v27843, maskMove42), (EN.Certificate.SharedKeys.v29031, maskMove97), (EN.Certificate.SharedKeys.v29105, maskMove43), (EN.Certificate.SharedKeys.v29237, maskMove22), (EN.Certificate.SharedKeys.v31746, maskMove44), (EN.Certificate.SharedKeys.v31800, maskMove24), (EN.Certificate.SharedKeys.v32604, maskMove45), (EN.Certificate.SharedKeys.v32670, maskMove26), (EN.Certificate.SharedKeys.v33210, maskMove46), (EN.Certificate.SharedKeys.v33288, maskMove28), (EN.Certificate.SharedKeys.v33423, maskMove47), (EN.Certificate.SharedKeys.v33501, maskMove30), (EN.Certificate.SharedKeys.v33723, maskMove48), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-519545) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06288, maskMove0), (EN.Certificate.SharedKeys.v18047, maskMove49), (EN.Certificate.SharedKeys.v18649, maskMove3), (EN.Certificate.SharedKeys.v19446, maskMove34), (EN.Certificate.SharedKeys.v19629, maskMove4), (EN.Certificate.SharedKeys.v22722, maskMove50), (EN.Certificate.SharedKeys.v22978, maskMove7), (EN.Certificate.SharedKeys.v23253, maskMove36), (EN.Certificate.SharedKeys.v23343, maskMove8), (EN.Certificate.SharedKeys.v24787, maskMove51), (EN.Certificate.SharedKeys.v25881, maskMove11), (EN.Certificate.SharedKeys.v26611, maskMove38), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v30496, maskMove52), (EN.Certificate.SharedKeys.v30547, maskMove15), (EN.Certificate.SharedKeys.v30988, maskMove40), (EN.Certificate.SharedKeys.v31048, maskMove16), (EN.Certificate.SharedKeys.v27499, maskMove53), (EN.Certificate.SharedKeys.v28342, maskMove19), (EN.Certificate.SharedKeys.v27843, maskMove42), (EN.Certificate.SharedKeys.v29031, maskMove97), (EN.Certificate.SharedKeys.v31389, maskMove54), (EN.Certificate.SharedKeys.v31435, maskMove23), (EN.Certificate.SharedKeys.v31746, maskMove44), (EN.Certificate.SharedKeys.v31800, maskMove24), (EN.Certificate.SharedKeys.v33101, maskMove55), (EN.Certificate.SharedKeys.v33143, maskMove27), (EN.Certificate.SharedKeys.v33210, maskMove46), (EN.Certificate.SharedKeys.v33288, maskMove28), (EN.Certificate.SharedKeys.v33567, maskMove56), (EN.Certificate.SharedKeys.v33645, maskMove31), (EN.Certificate.SharedKeys.v33723, maskMove48), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (447575) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06287, maskMove0), (EN.Certificate.SharedKeys.v18445, maskMove57), (EN.Certificate.SharedKeys.v18722, maskMove5), (EN.Certificate.SharedKeys.v19519, maskMove35), (EN.Certificate.SharedKeys.v19740, maskMove6), (EN.Certificate.SharedKeys.v22722, maskMove50), (EN.Certificate.SharedKeys.v22978, maskMove7), (EN.Certificate.SharedKeys.v23253, maskMove36), (EN.Certificate.SharedKeys.v23343, maskMove8), (EN.Certificate.SharedKeys.v26067, maskMove58), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v26988, maskMove39), (EN.Certificate.SharedKeys.v27078, maskMove14), (EN.Certificate.SharedKeys.v30496, maskMove52), (EN.Certificate.SharedKeys.v30547, maskMove15), (EN.Certificate.SharedKeys.v30988, maskMove40), (EN.Certificate.SharedKeys.v31048, maskMove16), (EN.Certificate.SharedKeys.v28453, maskMove59), (EN.Certificate.SharedKeys.v28563, maskMove21), (EN.Certificate.SharedKeys.v29105, maskMove43), (EN.Certificate.SharedKeys.v29237, maskMove22), (EN.Certificate.SharedKeys.v31389, maskMove54), (EN.Certificate.SharedKeys.v31435, maskMove23), (EN.Certificate.SharedKeys.v31746, maskMove44), (EN.Certificate.SharedKeys.v31800, maskMove24), (EN.Certificate.SharedKeys.v33321, maskMove60), (EN.Certificate.SharedKeys.v33359, maskMove29), (EN.Certificate.SharedKeys.v33423, maskMove47), (EN.Certificate.SharedKeys.v33501, maskMove30), (EN.Certificate.SharedKeys.v33567, maskMove56), (EN.Certificate.SharedKeys.v33645, maskMove31), (EN.Certificate.SharedKeys.v33723, maskMove48), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2049215) 67108864, #[(⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06286, maskMove0), (EN.Certificate.SharedKeys.v21802, maskMove98), (EN.Certificate.SharedKeys.v22185, maskMove9), (EN.Certificate.SharedKeys.v24215, maskMove37), (EN.Certificate.SharedKeys.v24337, maskMove10), (EN.Certificate.SharedKeys.v24787, maskMove51), (EN.Certificate.SharedKeys.v25881, maskMove11), (EN.Certificate.SharedKeys.v26611, maskMove38), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v26067, maskMove58), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v26988, maskMove39), (EN.Certificate.SharedKeys.v27078, maskMove14), (EN.Certificate.SharedKeys.v30496, maskMove52), (EN.Certificate.SharedKeys.v30547, maskMove15), (EN.Certificate.SharedKeys.v30988, maskMove40), (EN.Certificate.SharedKeys.v31048, maskMove16), (EN.Certificate.SharedKeys.v32129, maskMove99), (EN.Certificate.SharedKeys.v32180, maskMove25), (EN.Certificate.SharedKeys.v32604, maskMove45), (EN.Certificate.SharedKeys.v32670, maskMove26), (EN.Certificate.SharedKeys.v33101, maskMove55), (EN.Certificate.SharedKeys.v33143, maskMove27), (EN.Certificate.SharedKeys.v33210, maskMove46), (EN.Certificate.SharedKeys.v33288, maskMove28), (EN.Certificate.SharedKeys.v33321, maskMove60), (EN.Certificate.SharedKeys.v33359, maskMove29), (EN.Certificate.SharedKeys.v33423, maskMove47), (EN.Certificate.SharedKeys.v33501, maskMove30), (EN.Certificate.SharedKeys.v33567, maskMove56), (EN.Certificate.SharedKeys.v33645, maskMove31), (EN.Certificate.SharedKeys.v33723, maskMove48), (EN.Certificate.SharedKeys.v33814, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07152
end
