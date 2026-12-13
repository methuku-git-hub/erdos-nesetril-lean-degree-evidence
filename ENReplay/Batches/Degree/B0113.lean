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
namespace EN.Certificate.ReplayDegreeRows.Rows07232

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
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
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
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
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
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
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
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-947637) 16777216, #[(⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02574, maskMove0), (EN.Certificate.SharedKeys.v06353, maskMove1), (EN.Certificate.SharedKeys.v07728, maskMove2), (EN.Certificate.SharedKeys.v09642, maskMove3), (EN.Certificate.SharedKeys.v10429, maskMove4), (EN.Certificate.SharedKeys.v12525, maskMove5), (EN.Certificate.SharedKeys.v12840, maskMove6), (EN.Certificate.SharedKeys.v12851, maskMove7), (EN.Certificate.SharedKeys.v13638, maskMove8), (EN.Certificate.SharedKeys.v10386, maskMove9), (EN.Certificate.SharedKeys.v11133, maskMove10), (EN.Certificate.SharedKeys.v13477, maskMove11), (EN.Certificate.SharedKeys.v13851, maskMove12), (EN.Certificate.SharedKeys.v14663, maskMove13), (EN.Certificate.SharedKeys.v14738, maskMove14), (EN.Certificate.SharedKeys.v14760, maskMove15), (EN.Certificate.SharedKeys.v15053, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1811063) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02583, maskMove0), (EN.Certificate.SharedKeys.v05501, maskMove17), (EN.Certificate.SharedKeys.v07634, maskMove18), (EN.Certificate.SharedKeys.v07728, maskMove2), (EN.Certificate.SharedKeys.v10429, maskMove4), (EN.Certificate.SharedKeys.v09621, maskMove19), (EN.Certificate.SharedKeys.v10441, maskMove20), (EN.Certificate.SharedKeys.v12840, maskMove6), (EN.Certificate.SharedKeys.v13638, maskMove8), (EN.Certificate.SharedKeys.v09866, maskMove21), (EN.Certificate.SharedKeys.v13045, maskMove22), (EN.Certificate.SharedKeys.v11133, maskMove10), (EN.Certificate.SharedKeys.v13851, maskMove12), (EN.Certificate.SharedKeys.v13480, maskMove23), (EN.Certificate.SharedKeys.v13854, maskMove24), (EN.Certificate.SharedKeys.v14738, maskMove14), (EN.Certificate.SharedKeys.v15053, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3122925) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02578, maskMove0), (EN.Certificate.SharedKeys.v05521, maskMove25), (EN.Certificate.SharedKeys.v07634, maskMove18), (EN.Certificate.SharedKeys.v09642, maskMove3), (EN.Certificate.SharedKeys.v10429, maskMove4), (EN.Certificate.SharedKeys.v07731, maskMove26), (EN.Certificate.SharedKeys.v10441, maskMove20), (EN.Certificate.SharedKeys.v12851, maskMove7), (EN.Certificate.SharedKeys.v13638, maskMove8), (EN.Certificate.SharedKeys.v09892, maskMove27), (EN.Certificate.SharedKeys.v13045, maskMove22), (EN.Certificate.SharedKeys.v13477, maskMove11), (EN.Certificate.SharedKeys.v13851, maskMove12), (EN.Certificate.SharedKeys.v11136, maskMove28), (EN.Certificate.SharedKeys.v13854, maskMove24), (EN.Certificate.SharedKeys.v14760, maskMove15), (EN.Certificate.SharedKeys.v15053, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2107663) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02572, maskMove0), (EN.Certificate.SharedKeys.v08305, maskMove29), (EN.Certificate.SharedKeys.v09866, maskMove21), (EN.Certificate.SharedKeys.v09892, maskMove27), (EN.Certificate.SharedKeys.v13045, maskMove22), (EN.Certificate.SharedKeys.v10386, maskMove9), (EN.Certificate.SharedKeys.v11133, maskMove10), (EN.Certificate.SharedKeys.v13477, maskMove11), (EN.Certificate.SharedKeys.v13851, maskMove12), (EN.Certificate.SharedKeys.v10294, maskMove30), (EN.Certificate.SharedKeys.v13480, maskMove23), (EN.Certificate.SharedKeys.v11136, maskMove28), (EN.Certificate.SharedKeys.v13854, maskMove24), (EN.Certificate.SharedKeys.v14663, maskMove13), (EN.Certificate.SharedKeys.v14738, maskMove14), (EN.Certificate.SharedKeys.v14760, maskMove15), (EN.Certificate.SharedKeys.v15053, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4166429) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02573, maskMove0), (EN.Certificate.SharedKeys.v06230, maskMove31), (EN.Certificate.SharedKeys.v09621, maskMove19), (EN.Certificate.SharedKeys.v07731, maskMove26), (EN.Certificate.SharedKeys.v10441, maskMove20), (EN.Certificate.SharedKeys.v12525, maskMove5), (EN.Certificate.SharedKeys.v12840, maskMove6), (EN.Certificate.SharedKeys.v12851, maskMove7), (EN.Certificate.SharedKeys.v13638, maskMove8), (EN.Certificate.SharedKeys.v10294, maskMove30), (EN.Certificate.SharedKeys.v13480, maskMove23), (EN.Certificate.SharedKeys.v11136, maskMove28), (EN.Certificate.SharedKeys.v13854, maskMove24), (EN.Certificate.SharedKeys.v14663, maskMove13), (EN.Certificate.SharedKeys.v14738, maskMove14), (EN.Certificate.SharedKeys.v14760, maskMove15), (EN.Certificate.SharedKeys.v15053, maskMove16)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (81371) 16777216, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06353, maskMove32), (EN.Certificate.SharedKeys.v16571, maskMove33), (EN.Certificate.SharedKeys.v17343, maskMove34), (EN.Certificate.SharedKeys.v18667, maskMove35), (EN.Certificate.SharedKeys.v19642, maskMove36), (EN.Certificate.SharedKeys.v18731, maskMove37), (EN.Certificate.SharedKeys.v19753, maskMove38), (EN.Certificate.SharedKeys.v22991, maskMove39), (EN.Certificate.SharedKeys.v23355, maskMove40), (EN.Certificate.SharedKeys.v22213, maskMove41), (EN.Certificate.SharedKeys.v24349, maskMove42), (EN.Certificate.SharedKeys.v25902, maskMove43), (EN.Certificate.SharedKeys.v26879, maskMove44), (EN.Certificate.SharedKeys.v26308, maskMove45), (EN.Certificate.SharedKeys.v27104, maskMove46), (EN.Certificate.SharedKeys.v30577, maskMove47), (EN.Certificate.SharedKeys.v31087, maskMove48), (EN.Certificate.SharedKeys.v25179, maskMove49), (EN.Certificate.SharedKeys.v25365, maskMove50), (EN.Certificate.SharedKeys.v28348, maskMove51), (EN.Certificate.SharedKeys.v29006, maskMove52), (EN.Certificate.SharedKeys.v28574, maskMove53), (EN.Certificate.SharedKeys.v29255, maskMove54), (EN.Certificate.SharedKeys.v31465, maskMove55), (EN.Certificate.SharedKeys.v31839, maskMove56), (EN.Certificate.SharedKeys.v32202, maskMove57), (EN.Certificate.SharedKeys.v32700, maskMove58), (EN.Certificate.SharedKeys.v33153, maskMove59), (EN.Certificate.SharedKeys.v33297, maskMove60), (EN.Certificate.SharedKeys.v33369, maskMove61), (EN.Certificate.SharedKeys.v33510, maskMove62), (EN.Certificate.SharedKeys.v33654, maskMove63), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-628955) 33554432, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06352, maskMove32), (EN.Certificate.SharedKeys.v16935, maskMove65), (EN.Certificate.SharedKeys.v17343, maskMove34), (EN.Certificate.SharedKeys.v19455, maskMove66), (EN.Certificate.SharedKeys.v19642, maskMove36), (EN.Certificate.SharedKeys.v19537, maskMove67), (EN.Certificate.SharedKeys.v19753, maskMove38), (EN.Certificate.SharedKeys.v23264, maskMove68), (EN.Certificate.SharedKeys.v23355, maskMove40), (EN.Certificate.SharedKeys.v24226, maskMove69), (EN.Certificate.SharedKeys.v24349, maskMove42), (EN.Certificate.SharedKeys.v26626, maskMove70), (EN.Certificate.SharedKeys.v26879, maskMove44), (EN.Certificate.SharedKeys.v27006, maskMove71), (EN.Certificate.SharedKeys.v27104, maskMove46), (EN.Certificate.SharedKeys.v31003, maskMove72), (EN.Certificate.SharedKeys.v31087, maskMove48), (EN.Certificate.SharedKeys.v24889, maskMove73), (EN.Certificate.SharedKeys.v25365, maskMove50), (EN.Certificate.SharedKeys.v27816, maskMove74), (EN.Certificate.SharedKeys.v29006, maskMove52), (EN.Certificate.SharedKeys.v29123, maskMove75), (EN.Certificate.SharedKeys.v29255, maskMove54), (EN.Certificate.SharedKeys.v31755, maskMove76), (EN.Certificate.SharedKeys.v31839, maskMove56), (EN.Certificate.SharedKeys.v32634, maskMove77), (EN.Certificate.SharedKeys.v32700, maskMove58), (EN.Certificate.SharedKeys.v33219, maskMove78), (EN.Certificate.SharedKeys.v33297, maskMove60), (EN.Certificate.SharedKeys.v33432, maskMove79), (EN.Certificate.SharedKeys.v33510, maskMove62), (EN.Certificate.SharedKeys.v33732, maskMove80), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-337995) 8388608, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06351, maskMove32), (EN.Certificate.SharedKeys.v18032, maskMove81), (EN.Certificate.SharedKeys.v18667, maskMove35), (EN.Certificate.SharedKeys.v19455, maskMove66), (EN.Certificate.SharedKeys.v19642, maskMove36), (EN.Certificate.SharedKeys.v22735, maskMove82), (EN.Certificate.SharedKeys.v22991, maskMove39), (EN.Certificate.SharedKeys.v23264, maskMove68), (EN.Certificate.SharedKeys.v23355, maskMove40), (EN.Certificate.SharedKeys.v24769, maskMove83), (EN.Certificate.SharedKeys.v25902, maskMove43), (EN.Certificate.SharedKeys.v26626, maskMove70), (EN.Certificate.SharedKeys.v26879, maskMove44), (EN.Certificate.SharedKeys.v30505, maskMove84), (EN.Certificate.SharedKeys.v30577, maskMove47), (EN.Certificate.SharedKeys.v31003, maskMove72), (EN.Certificate.SharedKeys.v31087, maskMove48), (EN.Certificate.SharedKeys.v27469, maskMove85), (EN.Certificate.SharedKeys.v28348, maskMove51), (EN.Certificate.SharedKeys.v27816, maskMove74), (EN.Certificate.SharedKeys.v29006, maskMove52), (EN.Certificate.SharedKeys.v31393, maskMove86), (EN.Certificate.SharedKeys.v31465, maskMove55), (EN.Certificate.SharedKeys.v31755, maskMove76), (EN.Certificate.SharedKeys.v31839, maskMove56), (EN.Certificate.SharedKeys.v33111, maskMove87), (EN.Certificate.SharedKeys.v33153, maskMove59), (EN.Certificate.SharedKeys.v33219, maskMove78), (EN.Certificate.SharedKeys.v33297, maskMove60), (EN.Certificate.SharedKeys.v33576, maskMove88), (EN.Certificate.SharedKeys.v33654, maskMove63), (EN.Certificate.SharedKeys.v33732, maskMove80), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-116531) 33554432, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06350, maskMove32), (EN.Certificate.SharedKeys.v18465, maskMove89), (EN.Certificate.SharedKeys.v18731, maskMove37), (EN.Certificate.SharedKeys.v19537, maskMove67), (EN.Certificate.SharedKeys.v19753, maskMove38), (EN.Certificate.SharedKeys.v22735, maskMove82), (EN.Certificate.SharedKeys.v22991, maskMove39), (EN.Certificate.SharedKeys.v23264, maskMove68), (EN.Certificate.SharedKeys.v23355, maskMove40), (EN.Certificate.SharedKeys.v26101, maskMove90), (EN.Certificate.SharedKeys.v26308, maskMove45), (EN.Certificate.SharedKeys.v27006, maskMove71), (EN.Certificate.SharedKeys.v27104, maskMove46), (EN.Certificate.SharedKeys.v30505, maskMove84), (EN.Certificate.SharedKeys.v30577, maskMove47), (EN.Certificate.SharedKeys.v31003, maskMove72), (EN.Certificate.SharedKeys.v31087, maskMove48), (EN.Certificate.SharedKeys.v28464, maskMove91), (EN.Certificate.SharedKeys.v28574, maskMove53), (EN.Certificate.SharedKeys.v29123, maskMove75), (EN.Certificate.SharedKeys.v29255, maskMove54), (EN.Certificate.SharedKeys.v31393, maskMove86), (EN.Certificate.SharedKeys.v31465, maskMove55), (EN.Certificate.SharedKeys.v31755, maskMove76), (EN.Certificate.SharedKeys.v31839, maskMove56), (EN.Certificate.SharedKeys.v33331, maskMove92), (EN.Certificate.SharedKeys.v33369, maskMove61), (EN.Certificate.SharedKeys.v33432, maskMove79), (EN.Certificate.SharedKeys.v33510, maskMove62), (EN.Certificate.SharedKeys.v33576, maskMove88), (EN.Certificate.SharedKeys.v33654, maskMove63), (EN.Certificate.SharedKeys.v33732, maskMove80), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-92143) 1048576, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06349, maskMove32), (EN.Certificate.SharedKeys.v21810, maskMove93), (EN.Certificate.SharedKeys.v22213, maskMove41), (EN.Certificate.SharedKeys.v24226, maskMove69), (EN.Certificate.SharedKeys.v24349, maskMove42), (EN.Certificate.SharedKeys.v24769, maskMove83), (EN.Certificate.SharedKeys.v25902, maskMove43), (EN.Certificate.SharedKeys.v26626, maskMove70), (EN.Certificate.SharedKeys.v26879, maskMove44), (EN.Certificate.SharedKeys.v26101, maskMove90), (EN.Certificate.SharedKeys.v26308, maskMove45), (EN.Certificate.SharedKeys.v27006, maskMove71), (EN.Certificate.SharedKeys.v27104, maskMove46), (EN.Certificate.SharedKeys.v30505, maskMove84), (EN.Certificate.SharedKeys.v30577, maskMove47), (EN.Certificate.SharedKeys.v31003, maskMove72), (EN.Certificate.SharedKeys.v31087, maskMove48), (EN.Certificate.SharedKeys.v32133, maskMove94), (EN.Certificate.SharedKeys.v32202, maskMove57), (EN.Certificate.SharedKeys.v32634, maskMove77), (EN.Certificate.SharedKeys.v32700, maskMove58), (EN.Certificate.SharedKeys.v33111, maskMove87), (EN.Certificate.SharedKeys.v33153, maskMove59), (EN.Certificate.SharedKeys.v33219, maskMove78), (EN.Certificate.SharedKeys.v33297, maskMove60), (EN.Certificate.SharedKeys.v33331, maskMove92), (EN.Certificate.SharedKeys.v33369, maskMove61), (EN.Certificate.SharedKeys.v33432, maskMove79), (EN.Certificate.SharedKeys.v33510, maskMove62), (EN.Certificate.SharedKeys.v33576, maskMove88), (EN.Certificate.SharedKeys.v33654, maskMove63), (EN.Certificate.SharedKeys.v33732, maskMove80), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 4 ⟨762, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-183863) 67108864, #[(⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06348, maskMove32), (EN.Certificate.SharedKeys.v24677, maskMove95), (EN.Certificate.SharedKeys.v25179, maskMove49), (EN.Certificate.SharedKeys.v24889, maskMove73), (EN.Certificate.SharedKeys.v25365, maskMove50), (EN.Certificate.SharedKeys.v27469, maskMove85), (EN.Certificate.SharedKeys.v28348, maskMove51), (EN.Certificate.SharedKeys.v27816, maskMove74), (EN.Certificate.SharedKeys.v29006, maskMove52), (EN.Certificate.SharedKeys.v28464, maskMove91), (EN.Certificate.SharedKeys.v28574, maskMove53), (EN.Certificate.SharedKeys.v29123, maskMove75), (EN.Certificate.SharedKeys.v29255, maskMove54), (EN.Certificate.SharedKeys.v31393, maskMove86), (EN.Certificate.SharedKeys.v31465, maskMove55), (EN.Certificate.SharedKeys.v31755, maskMove76), (EN.Certificate.SharedKeys.v31839, maskMove56), (EN.Certificate.SharedKeys.v32133, maskMove94), (EN.Certificate.SharedKeys.v32202, maskMove57), (EN.Certificate.SharedKeys.v32634, maskMove77), (EN.Certificate.SharedKeys.v32700, maskMove58), (EN.Certificate.SharedKeys.v33111, maskMove87), (EN.Certificate.SharedKeys.v33153, maskMove59), (EN.Certificate.SharedKeys.v33219, maskMove78), (EN.Certificate.SharedKeys.v33297, maskMove60), (EN.Certificate.SharedKeys.v33331, maskMove92), (EN.Certificate.SharedKeys.v33369, maskMove61), (EN.Certificate.SharedKeys.v33432, maskMove79), (EN.Certificate.SharedKeys.v33510, maskMove62), (EN.Certificate.SharedKeys.v33576, maskMove88), (EN.Certificate.SharedKeys.v33654, maskMove63), (EN.Certificate.SharedKeys.v33732, maskMove80), (EN.Certificate.SharedKeys.v33823, maskMove64)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1733509) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02591, maskMove0), (EN.Certificate.SharedKeys.v06360, maskMove31), (EN.Certificate.SharedKeys.v09635, maskMove19), (EN.Certificate.SharedKeys.v07747, maskMove96), (EN.Certificate.SharedKeys.v10457, maskMove20), (EN.Certificate.SharedKeys.v12531, maskMove5), (EN.Certificate.SharedKeys.v12845, maskMove97), (EN.Certificate.SharedKeys.v12858, maskMove98), (EN.Certificate.SharedKeys.v13644, maskMove8), (EN.Certificate.SharedKeys.v10391, maskMove30), (EN.Certificate.SharedKeys.v13510, maskMove23), (EN.Certificate.SharedKeys.v11161, maskMove28), (EN.Certificate.SharedKeys.v13886, maskMove24), (EN.Certificate.SharedKeys.v14655, maskMove99), (EN.Certificate.SharedKeys.v14728, maskMove14), (EN.Certificate.SharedKeys.v14777, maskMove15), (EN.Certificate.SharedKeys.v15059, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1338617) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02598, maskMove0), (EN.Certificate.SharedKeys.v05529, maskMove25), (EN.Certificate.SharedKeys.v07640, maskMove18), (EN.Certificate.SharedKeys.v09648, maskMove3), (EN.Certificate.SharedKeys.v10434, maskMove4), (EN.Certificate.SharedKeys.v07747, maskMove96), (EN.Certificate.SharedKeys.v10457, maskMove20), (EN.Certificate.SharedKeys.v12858, maskMove98), (EN.Certificate.SharedKeys.v13644, maskMove8), (EN.Certificate.SharedKeys.v09880, maskMove27), (EN.Certificate.SharedKeys.v13035, maskMove22), (EN.Certificate.SharedKeys.v13466, maskMove11), (EN.Certificate.SharedKeys.v13840, maskMove12), (EN.Certificate.SharedKeys.v11161, maskMove28), (EN.Certificate.SharedKeys.v13886, maskMove24), (EN.Certificate.SharedKeys.v14777, maskMove15), (EN.Certificate.SharedKeys.v15059, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1007975) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02603, maskMove0), (EN.Certificate.SharedKeys.v05507, maskMove17), (EN.Certificate.SharedKeys.v07640, maskMove18), (EN.Certificate.SharedKeys.v07718, maskMove100), (EN.Certificate.SharedKeys.v10434, maskMove4), (EN.Certificate.SharedKeys.v09635, maskMove19), (EN.Certificate.SharedKeys.v10457, maskMove20), (EN.Certificate.SharedKeys.v12845, maskMove97), (EN.Certificate.SharedKeys.v13644, maskMove8), (EN.Certificate.SharedKeys.v09808, maskMove21), (EN.Certificate.SharedKeys.v13035, maskMove22), (EN.Certificate.SharedKeys.v11083, maskMove10), (EN.Certificate.SharedKeys.v13840, maskMove12), (EN.Certificate.SharedKeys.v13510, maskMove23), (EN.Certificate.SharedKeys.v13886, maskMove24), (EN.Certificate.SharedKeys.v14728, maskMove14), (EN.Certificate.SharedKeys.v15059, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2431593) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02590, maskMove0), (EN.Certificate.SharedKeys.v08248, maskMove29), (EN.Certificate.SharedKeys.v09808, maskMove21), (EN.Certificate.SharedKeys.v09880, maskMove27), (EN.Certificate.SharedKeys.v13035, maskMove22), (EN.Certificate.SharedKeys.v10360, maskMove9), (EN.Certificate.SharedKeys.v11083, maskMove10), (EN.Certificate.SharedKeys.v13466, maskMove11), (EN.Certificate.SharedKeys.v13840, maskMove12), (EN.Certificate.SharedKeys.v10391, maskMove30), (EN.Certificate.SharedKeys.v13510, maskMove23), (EN.Certificate.SharedKeys.v11161, maskMove28), (EN.Certificate.SharedKeys.v13886, maskMove24), (EN.Certificate.SharedKeys.v14655, maskMove99), (EN.Certificate.SharedKeys.v14728, maskMove14), (EN.Certificate.SharedKeys.v14777, maskMove15), (EN.Certificate.SharedKeys.v15059, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-301075) 8388608, #[(⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02594, maskMove0), (EN.Certificate.SharedKeys.v06342, maskMove1), (EN.Certificate.SharedKeys.v07718, maskMove100), (EN.Certificate.SharedKeys.v09648, maskMove3), (EN.Certificate.SharedKeys.v10434, maskMove4), (EN.Certificate.SharedKeys.v12531, maskMove5), (EN.Certificate.SharedKeys.v12845, maskMove97), (EN.Certificate.SharedKeys.v12858, maskMove98), (EN.Certificate.SharedKeys.v13644, maskMove8), (EN.Certificate.SharedKeys.v10360, maskMove9), (EN.Certificate.SharedKeys.v11083, maskMove10), (EN.Certificate.SharedKeys.v13466, maskMove11), (EN.Certificate.SharedKeys.v13840, maskMove12), (EN.Certificate.SharedKeys.v14655, maskMove99), (EN.Certificate.SharedKeys.v14728, maskMove14), (EN.Certificate.SharedKeys.v14777, maskMove15), (EN.Certificate.SharedKeys.v15059, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07248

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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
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
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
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
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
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
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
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
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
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
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1761563) 16777216, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06360, maskMove0), (EN.Certificate.SharedKeys.v16572, maskMove1), (EN.Certificate.SharedKeys.v17344, maskMove2), (EN.Certificate.SharedKeys.v18664, maskMove3), (EN.Certificate.SharedKeys.v19644, maskMove4), (EN.Certificate.SharedKeys.v18732, maskMove5), (EN.Certificate.SharedKeys.v19754, maskMove6), (EN.Certificate.SharedKeys.v22992, maskMove7), (EN.Certificate.SharedKeys.v23357, maskMove8), (EN.Certificate.SharedKeys.v22222, maskMove9), (EN.Certificate.SharedKeys.v24351, maskMove10), (EN.Certificate.SharedKeys.v25901, maskMove11), (EN.Certificate.SharedKeys.v26882, maskMove12), (EN.Certificate.SharedKeys.v26313, maskMove13), (EN.Certificate.SharedKeys.v27107, maskMove14), (EN.Certificate.SharedKeys.v30578, maskMove15), (EN.Certificate.SharedKeys.v31088, maskMove16), (EN.Certificate.SharedKeys.v25181, maskMove17), (EN.Certificate.SharedKeys.v25370, maskMove18), (EN.Certificate.SharedKeys.v28351, maskMove19), (EN.Certificate.SharedKeys.v29012, maskMove20), (EN.Certificate.SharedKeys.v28577, maskMove21), (EN.Certificate.SharedKeys.v29258, maskMove22), (EN.Certificate.SharedKeys.v31466, maskMove23), (EN.Certificate.SharedKeys.v31840, maskMove24), (EN.Certificate.SharedKeys.v32203, maskMove25), (EN.Certificate.SharedKeys.v32701, maskMove26), (EN.Certificate.SharedKeys.v33154, maskMove27), (EN.Certificate.SharedKeys.v33298, maskMove28), (EN.Certificate.SharedKeys.v33370, maskMove29), (EN.Certificate.SharedKeys.v33511, maskMove30), (EN.Certificate.SharedKeys.v33655, maskMove31), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1613885) 33554432, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06359, maskMove0), (EN.Certificate.SharedKeys.v16940, maskMove33), (EN.Certificate.SharedKeys.v17344, maskMove2), (EN.Certificate.SharedKeys.v19456, maskMove34), (EN.Certificate.SharedKeys.v19644, maskMove4), (EN.Certificate.SharedKeys.v19538, maskMove35), (EN.Certificate.SharedKeys.v19754, maskMove6), (EN.Certificate.SharedKeys.v23265, maskMove36), (EN.Certificate.SharedKeys.v23357, maskMove8), (EN.Certificate.SharedKeys.v24229, maskMove37), (EN.Certificate.SharedKeys.v24351, maskMove10), (EN.Certificate.SharedKeys.v26629, maskMove38), (EN.Certificate.SharedKeys.v26882, maskMove12), (EN.Certificate.SharedKeys.v27009, maskMove39), (EN.Certificate.SharedKeys.v27107, maskMove14), (EN.Certificate.SharedKeys.v31007, maskMove40), (EN.Certificate.SharedKeys.v31088, maskMove16), (EN.Certificate.SharedKeys.v24893, maskMove41), (EN.Certificate.SharedKeys.v25370, maskMove18), (EN.Certificate.SharedKeys.v27821, maskMove42), (EN.Certificate.SharedKeys.v29012, maskMove20), (EN.Certificate.SharedKeys.v29126, maskMove43), (EN.Certificate.SharedKeys.v29258, maskMove22), (EN.Certificate.SharedKeys.v31759, maskMove44), (EN.Certificate.SharedKeys.v31840, maskMove24), (EN.Certificate.SharedKeys.v32635, maskMove45), (EN.Certificate.SharedKeys.v32701, maskMove26), (EN.Certificate.SharedKeys.v33220, maskMove46), (EN.Certificate.SharedKeys.v33298, maskMove28), (EN.Certificate.SharedKeys.v33433, maskMove47), (EN.Certificate.SharedKeys.v33511, maskMove30), (EN.Certificate.SharedKeys.v33733, maskMove48), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3417827) 67108864, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06358, maskMove0), (EN.Certificate.SharedKeys.v18028, maskMove49), (EN.Certificate.SharedKeys.v18664, maskMove3), (EN.Certificate.SharedKeys.v19456, maskMove34), (EN.Certificate.SharedKeys.v19644, maskMove4), (EN.Certificate.SharedKeys.v22736, maskMove50), (EN.Certificate.SharedKeys.v22992, maskMove7), (EN.Certificate.SharedKeys.v23265, maskMove36), (EN.Certificate.SharedKeys.v23357, maskMove8), (EN.Certificate.SharedKeys.v24766, maskMove51), (EN.Certificate.SharedKeys.v25901, maskMove11), (EN.Certificate.SharedKeys.v26629, maskMove38), (EN.Certificate.SharedKeys.v26882, maskMove12), (EN.Certificate.SharedKeys.v30509, maskMove52), (EN.Certificate.SharedKeys.v30578, maskMove15), (EN.Certificate.SharedKeys.v31007, maskMove40), (EN.Certificate.SharedKeys.v31088, maskMove16), (EN.Certificate.SharedKeys.v27468, maskMove53), (EN.Certificate.SharedKeys.v28351, maskMove19), (EN.Certificate.SharedKeys.v27821, maskMove42), (EN.Certificate.SharedKeys.v29012, maskMove20), (EN.Certificate.SharedKeys.v31397, maskMove54), (EN.Certificate.SharedKeys.v31466, maskMove23), (EN.Certificate.SharedKeys.v31759, maskMove44), (EN.Certificate.SharedKeys.v31840, maskMove24), (EN.Certificate.SharedKeys.v33112, maskMove55), (EN.Certificate.SharedKeys.v33154, maskMove27), (EN.Certificate.SharedKeys.v33220, maskMove46), (EN.Certificate.SharedKeys.v33298, maskMove28), (EN.Certificate.SharedKeys.v33577, maskMove56), (EN.Certificate.SharedKeys.v33655, maskMove31), (EN.Certificate.SharedKeys.v33733, maskMove48), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111441) 4194304, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06357, maskMove0), (EN.Certificate.SharedKeys.v18459, maskMove57), (EN.Certificate.SharedKeys.v18732, maskMove5), (EN.Certificate.SharedKeys.v19538, maskMove35), (EN.Certificate.SharedKeys.v19754, maskMove6), (EN.Certificate.SharedKeys.v22736, maskMove50), (EN.Certificate.SharedKeys.v22992, maskMove7), (EN.Certificate.SharedKeys.v23265, maskMove36), (EN.Certificate.SharedKeys.v23357, maskMove8), (EN.Certificate.SharedKeys.v26098, maskMove58), (EN.Certificate.SharedKeys.v26313, maskMove13), (EN.Certificate.SharedKeys.v27009, maskMove39), (EN.Certificate.SharedKeys.v27107, maskMove14), (EN.Certificate.SharedKeys.v30509, maskMove52), (EN.Certificate.SharedKeys.v30578, maskMove15), (EN.Certificate.SharedKeys.v31007, maskMove40), (EN.Certificate.SharedKeys.v31088, maskMove16), (EN.Certificate.SharedKeys.v28467, maskMove59), (EN.Certificate.SharedKeys.v28577, maskMove21), (EN.Certificate.SharedKeys.v29126, maskMove43), (EN.Certificate.SharedKeys.v29258, maskMove22), (EN.Certificate.SharedKeys.v31397, maskMove54), (EN.Certificate.SharedKeys.v31466, maskMove23), (EN.Certificate.SharedKeys.v31759, maskMove44), (EN.Certificate.SharedKeys.v31840, maskMove24), (EN.Certificate.SharedKeys.v33332, maskMove60), (EN.Certificate.SharedKeys.v33370, maskMove29), (EN.Certificate.SharedKeys.v33433, maskMove47), (EN.Certificate.SharedKeys.v33511, maskMove30), (EN.Certificate.SharedKeys.v33577, maskMove56), (EN.Certificate.SharedKeys.v33655, maskMove31), (EN.Certificate.SharedKeys.v33733, maskMove48), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-817965) 33554432, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06356, maskMove0), (EN.Certificate.SharedKeys.v21819, maskMove61), (EN.Certificate.SharedKeys.v22222, maskMove9), (EN.Certificate.SharedKeys.v24229, maskMove37), (EN.Certificate.SharedKeys.v24351, maskMove10), (EN.Certificate.SharedKeys.v24766, maskMove51), (EN.Certificate.SharedKeys.v25901, maskMove11), (EN.Certificate.SharedKeys.v26629, maskMove38), (EN.Certificate.SharedKeys.v26882, maskMove12), (EN.Certificate.SharedKeys.v26098, maskMove58), (EN.Certificate.SharedKeys.v26313, maskMove13), (EN.Certificate.SharedKeys.v27009, maskMove39), (EN.Certificate.SharedKeys.v27107, maskMove14), (EN.Certificate.SharedKeys.v30509, maskMove52), (EN.Certificate.SharedKeys.v30578, maskMove15), (EN.Certificate.SharedKeys.v31007, maskMove40), (EN.Certificate.SharedKeys.v31088, maskMove16), (EN.Certificate.SharedKeys.v32152, maskMove62), (EN.Certificate.SharedKeys.v32203, maskMove25), (EN.Certificate.SharedKeys.v32635, maskMove45), (EN.Certificate.SharedKeys.v32701, maskMove26), (EN.Certificate.SharedKeys.v33112, maskMove55), (EN.Certificate.SharedKeys.v33154, maskMove27), (EN.Certificate.SharedKeys.v33220, maskMove46), (EN.Certificate.SharedKeys.v33298, maskMove28), (EN.Certificate.SharedKeys.v33332, maskMove60), (EN.Certificate.SharedKeys.v33370, maskMove29), (EN.Certificate.SharedKeys.v33433, maskMove47), (EN.Certificate.SharedKeys.v33511, maskMove30), (EN.Certificate.SharedKeys.v33577, maskMove56), (EN.Certificate.SharedKeys.v33655, maskMove31), (EN.Certificate.SharedKeys.v33733, maskMove48), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-404123) 67108864, #[(⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06355, maskMove0), (EN.Certificate.SharedKeys.v24682, maskMove63), (EN.Certificate.SharedKeys.v25181, maskMove17), (EN.Certificate.SharedKeys.v24893, maskMove41), (EN.Certificate.SharedKeys.v25370, maskMove18), (EN.Certificate.SharedKeys.v27468, maskMove53), (EN.Certificate.SharedKeys.v28351, maskMove19), (EN.Certificate.SharedKeys.v27821, maskMove42), (EN.Certificate.SharedKeys.v29012, maskMove20), (EN.Certificate.SharedKeys.v28467, maskMove59), (EN.Certificate.SharedKeys.v28577, maskMove21), (EN.Certificate.SharedKeys.v29126, maskMove43), (EN.Certificate.SharedKeys.v29258, maskMove22), (EN.Certificate.SharedKeys.v31397, maskMove54), (EN.Certificate.SharedKeys.v31466, maskMove23), (EN.Certificate.SharedKeys.v31759, maskMove44), (EN.Certificate.SharedKeys.v31840, maskMove24), (EN.Certificate.SharedKeys.v32152, maskMove62), (EN.Certificate.SharedKeys.v32203, maskMove25), (EN.Certificate.SharedKeys.v32635, maskMove45), (EN.Certificate.SharedKeys.v32701, maskMove26), (EN.Certificate.SharedKeys.v33112, maskMove55), (EN.Certificate.SharedKeys.v33154, maskMove27), (EN.Certificate.SharedKeys.v33220, maskMove46), (EN.Certificate.SharedKeys.v33298, maskMove28), (EN.Certificate.SharedKeys.v33332, maskMove60), (EN.Certificate.SharedKeys.v33370, maskMove29), (EN.Certificate.SharedKeys.v33433, maskMove47), (EN.Certificate.SharedKeys.v33511, maskMove30), (EN.Certificate.SharedKeys.v33577, maskMove56), (EN.Certificate.SharedKeys.v33655, maskMove31), (EN.Certificate.SharedKeys.v33733, maskMove48), (EN.Certificate.SharedKeys.v33824, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2646671) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02726, maskMove64), (EN.Certificate.SharedKeys.v06367, maskMove65), (EN.Certificate.SharedKeys.v07753, maskMove66), (EN.Certificate.SharedKeys.v09736, maskMove67), (EN.Certificate.SharedKeys.v10583, maskMove68), (EN.Certificate.SharedKeys.v12570, maskMove69), (EN.Certificate.SharedKeys.v12932, maskMove70), (EN.Certificate.SharedKeys.v12987, maskMove71), (EN.Certificate.SharedKeys.v13772, maskMove72), (EN.Certificate.SharedKeys.v10358, maskMove73), (EN.Certificate.SharedKeys.v11080, maskMove74), (EN.Certificate.SharedKeys.v13524, maskMove75), (EN.Certificate.SharedKeys.v13899, maskMove76), (EN.Certificate.SharedKeys.v14653, maskMove77), (EN.Certificate.SharedKeys.v14784, maskMove78), (EN.Certificate.SharedKeys.v14871, maskMove79), (EN.Certificate.SharedKeys.v15105, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (262513) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02735, maskMove64), (EN.Certificate.SharedKeys.v05585, maskMove81), (EN.Certificate.SharedKeys.v07682, maskMove82), (EN.Certificate.SharedKeys.v07753, maskMove66), (EN.Certificate.SharedKeys.v10583, maskMove68), (EN.Certificate.SharedKeys.v09669, maskMove83), (EN.Certificate.SharedKeys.v10686, maskMove84), (EN.Certificate.SharedKeys.v12932, maskMove70), (EN.Certificate.SharedKeys.v13772, maskMove72), (EN.Certificate.SharedKeys.v09803, maskMove85), (EN.Certificate.SharedKeys.v13060, maskMove86), (EN.Certificate.SharedKeys.v11080, maskMove74), (EN.Certificate.SharedKeys.v13899, maskMove76), (EN.Certificate.SharedKeys.v13600, maskMove87), (EN.Certificate.SharedKeys.v14039, maskMove88), (EN.Certificate.SharedKeys.v14784, maskMove78), (EN.Certificate.SharedKeys.v15105, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1463949) 67108864, #[(⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02730, maskMove64), (EN.Certificate.SharedKeys.v05668, maskMove89), (EN.Certificate.SharedKeys.v07682, maskMove82), (EN.Certificate.SharedKeys.v09736, maskMove67), (EN.Certificate.SharedKeys.v10583, maskMove68), (EN.Certificate.SharedKeys.v07862, maskMove90), (EN.Certificate.SharedKeys.v10686, maskMove84), (EN.Certificate.SharedKeys.v12987, maskMove71), (EN.Certificate.SharedKeys.v13772, maskMove72), (EN.Certificate.SharedKeys.v09983, maskMove91), (EN.Certificate.SharedKeys.v13060, maskMove86), (EN.Certificate.SharedKeys.v13524, maskMove75), (EN.Certificate.SharedKeys.v13899, maskMove76), (EN.Certificate.SharedKeys.v11244, maskMove92), (EN.Certificate.SharedKeys.v14039, maskMove88), (EN.Certificate.SharedKeys.v14871, maskMove79), (EN.Certificate.SharedKeys.v15105, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-87347) 16777216, #[(⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02724, maskMove64), (EN.Certificate.SharedKeys.v08231, maskMove93), (EN.Certificate.SharedKeys.v09803, maskMove85), (EN.Certificate.SharedKeys.v09983, maskMove91), (EN.Certificate.SharedKeys.v13060, maskMove86), (EN.Certificate.SharedKeys.v10358, maskMove73), (EN.Certificate.SharedKeys.v11080, maskMove74), (EN.Certificate.SharedKeys.v13524, maskMove75), (EN.Certificate.SharedKeys.v13899, maskMove76), (EN.Certificate.SharedKeys.v10375, maskMove94), (EN.Certificate.SharedKeys.v13600, maskMove87), (EN.Certificate.SharedKeys.v11244, maskMove92), (EN.Certificate.SharedKeys.v14039, maskMove88), (EN.Certificate.SharedKeys.v14653, maskMove77), (EN.Certificate.SharedKeys.v14784, maskMove78), (EN.Certificate.SharedKeys.v14871, maskMove79), (EN.Certificate.SharedKeys.v15105, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-916925) 33554432, #[(⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02725, maskMove64), (EN.Certificate.SharedKeys.v06398, maskMove95), (EN.Certificate.SharedKeys.v09669, maskMove83), (EN.Certificate.SharedKeys.v07862, maskMove90), (EN.Certificate.SharedKeys.v10686, maskMove84), (EN.Certificate.SharedKeys.v12570, maskMove69), (EN.Certificate.SharedKeys.v12932, maskMove70), (EN.Certificate.SharedKeys.v12987, maskMove71), (EN.Certificate.SharedKeys.v13772, maskMove72), (EN.Certificate.SharedKeys.v10375, maskMove94), (EN.Certificate.SharedKeys.v13600, maskMove87), (EN.Certificate.SharedKeys.v11244, maskMove92), (EN.Certificate.SharedKeys.v14039, maskMove88), (EN.Certificate.SharedKeys.v14653, maskMove77), (EN.Certificate.SharedKeys.v14784, maskMove78), (EN.Certificate.SharedKeys.v14871, maskMove79), (EN.Certificate.SharedKeys.v15105, maskMove80)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-473503) 67108864, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06367, maskMove0), (EN.Certificate.SharedKeys.v16573, maskMove1), (EN.Certificate.SharedKeys.v17345, maskMove2), (EN.Certificate.SharedKeys.v18675, maskMove3), (EN.Certificate.SharedKeys.v19650, maskMove4), (EN.Certificate.SharedKeys.v18727, maskMove5), (EN.Certificate.SharedKeys.v19747, maskMove6), (EN.Certificate.SharedKeys.v22995, maskMove7), (EN.Certificate.SharedKeys.v23359, maskMove8), (EN.Certificate.SharedKeys.v22223, maskMove9), (EN.Certificate.SharedKeys.v24358, maskMove10), (EN.Certificate.SharedKeys.v25917, maskMove11), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v26303, maskMove13), (EN.Certificate.SharedKeys.v27097, maskMove14), (EN.Certificate.SharedKeys.v30579, maskMove15), (EN.Certificate.SharedKeys.v31089, maskMove16), (EN.Certificate.SharedKeys.v25182, maskMove17), (EN.Certificate.SharedKeys.v25380, maskMove18), (EN.Certificate.SharedKeys.v28352, maskMove19), (EN.Certificate.SharedKeys.v29023, maskMove20), (EN.Certificate.SharedKeys.v28567, maskMove21), (EN.Certificate.SharedKeys.v29248, maskMove22), (EN.Certificate.SharedKeys.v31467, maskMove23), (EN.Certificate.SharedKeys.v31841, maskMove24), (EN.Certificate.SharedKeys.v32204, maskMove25), (EN.Certificate.SharedKeys.v32702, maskMove26), (EN.Certificate.SharedKeys.v33155, maskMove27), (EN.Certificate.SharedKeys.v33299, maskMove28), (EN.Certificate.SharedKeys.v33367, maskMove96), (EN.Certificate.SharedKeys.v33512, maskMove30), (EN.Certificate.SharedKeys.v33656, maskMove31), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (641631) 33554432, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06366, maskMove0), (EN.Certificate.SharedKeys.v16941, maskMove33), (EN.Certificate.SharedKeys.v17345, maskMove2), (EN.Certificate.SharedKeys.v19457, maskMove34), (EN.Certificate.SharedKeys.v19650, maskMove4), (EN.Certificate.SharedKeys.v19529, maskMove35), (EN.Certificate.SharedKeys.v19747, maskMove6), (EN.Certificate.SharedKeys.v23267, maskMove36), (EN.Certificate.SharedKeys.v23359, maskMove8), (EN.Certificate.SharedKeys.v24231, maskMove97), (EN.Certificate.SharedKeys.v24358, maskMove10), (EN.Certificate.SharedKeys.v26642, maskMove38), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v26998, maskMove98), (EN.Certificate.SharedKeys.v27097, maskMove14), (EN.Certificate.SharedKeys.v31008, maskMove40), (EN.Certificate.SharedKeys.v31089, maskMove16), (EN.Certificate.SharedKeys.v24903, maskMove41), (EN.Certificate.SharedKeys.v25380, maskMove18), (EN.Certificate.SharedKeys.v27832, maskMove42), (EN.Certificate.SharedKeys.v29023, maskMove20), (EN.Certificate.SharedKeys.v29116, maskMove43), (EN.Certificate.SharedKeys.v29248, maskMove22), (EN.Certificate.SharedKeys.v31760, maskMove44), (EN.Certificate.SharedKeys.v31841, maskMove24), (EN.Certificate.SharedKeys.v32636, maskMove45), (EN.Certificate.SharedKeys.v32702, maskMove26), (EN.Certificate.SharedKeys.v33221, maskMove46), (EN.Certificate.SharedKeys.v33299, maskMove28), (EN.Certificate.SharedKeys.v33434, maskMove47), (EN.Certificate.SharedKeys.v33512, maskMove30), (EN.Certificate.SharedKeys.v33734, maskMove48), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (37499) 4194304, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06365, maskMove0), (EN.Certificate.SharedKeys.v18054, maskMove49), (EN.Certificate.SharedKeys.v18675, maskMove3), (EN.Certificate.SharedKeys.v19457, maskMove34), (EN.Certificate.SharedKeys.v19650, maskMove4), (EN.Certificate.SharedKeys.v22739, maskMove50), (EN.Certificate.SharedKeys.v22995, maskMove7), (EN.Certificate.SharedKeys.v23267, maskMove36), (EN.Certificate.SharedKeys.v23359, maskMove8), (EN.Certificate.SharedKeys.v24800, maskMove51), (EN.Certificate.SharedKeys.v25917, maskMove11), (EN.Certificate.SharedKeys.v26642, maskMove38), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v30510, maskMove52), (EN.Certificate.SharedKeys.v30579, maskMove15), (EN.Certificate.SharedKeys.v31008, maskMove40), (EN.Certificate.SharedKeys.v31089, maskMove16), (EN.Certificate.SharedKeys.v27500, maskMove53), (EN.Certificate.SharedKeys.v28352, maskMove19), (EN.Certificate.SharedKeys.v27832, maskMove42), (EN.Certificate.SharedKeys.v29023, maskMove20), (EN.Certificate.SharedKeys.v31398, maskMove54), (EN.Certificate.SharedKeys.v31467, maskMove23), (EN.Certificate.SharedKeys.v31760, maskMove44), (EN.Certificate.SharedKeys.v31841, maskMove24), (EN.Certificate.SharedKeys.v33113, maskMove55), (EN.Certificate.SharedKeys.v33155, maskMove27), (EN.Certificate.SharedKeys.v33221, maskMove46), (EN.Certificate.SharedKeys.v33299, maskMove28), (EN.Certificate.SharedKeys.v33578, maskMove56), (EN.Certificate.SharedKeys.v33656, maskMove31), (EN.Certificate.SharedKeys.v33734, maskMove48), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1006271) 33554432, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06364, maskMove0), (EN.Certificate.SharedKeys.v18452, maskMove57), (EN.Certificate.SharedKeys.v18727, maskMove5), (EN.Certificate.SharedKeys.v19529, maskMove35), (EN.Certificate.SharedKeys.v19747, maskMove6), (EN.Certificate.SharedKeys.v22739, maskMove50), (EN.Certificate.SharedKeys.v22995, maskMove7), (EN.Certificate.SharedKeys.v23267, maskMove36), (EN.Certificate.SharedKeys.v23359, maskMove8), (EN.Certificate.SharedKeys.v26085, maskMove58), (EN.Certificate.SharedKeys.v26303, maskMove13), (EN.Certificate.SharedKeys.v26998, maskMove98), (EN.Certificate.SharedKeys.v27097, maskMove14), (EN.Certificate.SharedKeys.v30510, maskMove52), (EN.Certificate.SharedKeys.v30579, maskMove15), (EN.Certificate.SharedKeys.v31008, maskMove40), (EN.Certificate.SharedKeys.v31089, maskMove16), (EN.Certificate.SharedKeys.v28457, maskMove59), (EN.Certificate.SharedKeys.v28567, maskMove21), (EN.Certificate.SharedKeys.v29116, maskMove43), (EN.Certificate.SharedKeys.v29248, maskMove22), (EN.Certificate.SharedKeys.v31398, maskMove54), (EN.Certificate.SharedKeys.v31467, maskMove23), (EN.Certificate.SharedKeys.v31760, maskMove44), (EN.Certificate.SharedKeys.v31841, maskMove24), (EN.Certificate.SharedKeys.v33329, maskMove99), (EN.Certificate.SharedKeys.v33367, maskMove96), (EN.Certificate.SharedKeys.v33434, maskMove47), (EN.Certificate.SharedKeys.v33512, maskMove30), (EN.Certificate.SharedKeys.v33578, maskMove56), (EN.Certificate.SharedKeys.v33656, maskMove31), (EN.Certificate.SharedKeys.v33734, maskMove48), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-75741) 8388608, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06363, maskMove0), (EN.Certificate.SharedKeys.v21820, maskMove100), (EN.Certificate.SharedKeys.v22223, maskMove9), (EN.Certificate.SharedKeys.v24231, maskMove97), (EN.Certificate.SharedKeys.v24358, maskMove10), (EN.Certificate.SharedKeys.v24800, maskMove51), (EN.Certificate.SharedKeys.v25917, maskMove11), (EN.Certificate.SharedKeys.v26642, maskMove38), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v26085, maskMove58), (EN.Certificate.SharedKeys.v26303, maskMove13), (EN.Certificate.SharedKeys.v26998, maskMove98), (EN.Certificate.SharedKeys.v27097, maskMove14), (EN.Certificate.SharedKeys.v30510, maskMove52), (EN.Certificate.SharedKeys.v30579, maskMove15), (EN.Certificate.SharedKeys.v31008, maskMove40), (EN.Certificate.SharedKeys.v31089, maskMove16), (EN.Certificate.SharedKeys.v32153, maskMove101), (EN.Certificate.SharedKeys.v32204, maskMove25), (EN.Certificate.SharedKeys.v32636, maskMove45), (EN.Certificate.SharedKeys.v32702, maskMove26), (EN.Certificate.SharedKeys.v33113, maskMove55), (EN.Certificate.SharedKeys.v33155, maskMove27), (EN.Certificate.SharedKeys.v33221, maskMove46), (EN.Certificate.SharedKeys.v33299, maskMove28), (EN.Certificate.SharedKeys.v33329, maskMove99), (EN.Certificate.SharedKeys.v33367, maskMove96), (EN.Certificate.SharedKeys.v33434, maskMove47), (EN.Certificate.SharedKeys.v33512, maskMove30), (EN.Certificate.SharedKeys.v33578, maskMove56), (EN.Certificate.SharedKeys.v33656, maskMove31), (EN.Certificate.SharedKeys.v33734, maskMove48), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows07248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07264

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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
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
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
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
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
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
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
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
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5229011) 67108864, #[(⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06362, maskMove0), (EN.Certificate.SharedKeys.v24683, maskMove1), (EN.Certificate.SharedKeys.v25182, maskMove2), (EN.Certificate.SharedKeys.v24903, maskMove3), (EN.Certificate.SharedKeys.v25380, maskMove4), (EN.Certificate.SharedKeys.v27500, maskMove5), (EN.Certificate.SharedKeys.v28352, maskMove6), (EN.Certificate.SharedKeys.v27832, maskMove7), (EN.Certificate.SharedKeys.v29023, maskMove8), (EN.Certificate.SharedKeys.v28457, maskMove9), (EN.Certificate.SharedKeys.v28567, maskMove10), (EN.Certificate.SharedKeys.v29116, maskMove11), (EN.Certificate.SharedKeys.v29248, maskMove12), (EN.Certificate.SharedKeys.v31398, maskMove13), (EN.Certificate.SharedKeys.v31467, maskMove14), (EN.Certificate.SharedKeys.v31760, maskMove15), (EN.Certificate.SharedKeys.v31841, maskMove16), (EN.Certificate.SharedKeys.v32153, maskMove17), (EN.Certificate.SharedKeys.v32204, maskMove18), (EN.Certificate.SharedKeys.v32636, maskMove19), (EN.Certificate.SharedKeys.v32702, maskMove20), (EN.Certificate.SharedKeys.v33113, maskMove21), (EN.Certificate.SharedKeys.v33155, maskMove22), (EN.Certificate.SharedKeys.v33221, maskMove23), (EN.Certificate.SharedKeys.v33299, maskMove24), (EN.Certificate.SharedKeys.v33329, maskMove25), (EN.Certificate.SharedKeys.v33367, maskMove26), (EN.Certificate.SharedKeys.v33434, maskMove27), (EN.Certificate.SharedKeys.v33512, maskMove28), (EN.Certificate.SharedKeys.v33578, maskMove29), (EN.Certificate.SharedKeys.v33656, maskMove30), (EN.Certificate.SharedKeys.v33734, maskMove31), (EN.Certificate.SharedKeys.v33825, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1177359) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02650, maskMove33), (EN.Certificate.SharedKeys.v06374, maskMove34), (EN.Certificate.SharedKeys.v07760, maskMove35), (EN.Certificate.SharedKeys.v09717, maskMove36), (EN.Certificate.SharedKeys.v10541, maskMove37), (EN.Certificate.SharedKeys.v12553, maskMove38), (EN.Certificate.SharedKeys.v12891, maskMove39), (EN.Certificate.SharedKeys.v12968, maskMove40), (EN.Certificate.SharedKeys.v13732, maskMove41), (EN.Certificate.SharedKeys.v10372, maskMove42), (EN.Certificate.SharedKeys.v11093, maskMove43), (EN.Certificate.SharedKeys.v13531, maskMove44), (EN.Certificate.SharedKeys.v13905, maskMove45), (EN.Certificate.SharedKeys.v14664, maskMove46), (EN.Certificate.SharedKeys.v14791, maskMove47), (EN.Certificate.SharedKeys.v14864, maskMove48), (EN.Certificate.SharedKeys.v15079, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1823155) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02659, maskMove33), (EN.Certificate.SharedKeys.v05550, maskMove50), (EN.Certificate.SharedKeys.v07658, maskMove51), (EN.Certificate.SharedKeys.v07760, maskMove35), (EN.Certificate.SharedKeys.v10541, maskMove37), (EN.Certificate.SharedKeys.v09627, maskMove52), (EN.Certificate.SharedKeys.v10637, maskMove53), (EN.Certificate.SharedKeys.v12891, maskMove39), (EN.Certificate.SharedKeys.v13732, maskMove41), (EN.Certificate.SharedKeys.v09817, maskMove54), (EN.Certificate.SharedKeys.v13073, maskMove55), (EN.Certificate.SharedKeys.v11093, maskMove43), (EN.Certificate.SharedKeys.v13905, maskMove45), (EN.Certificate.SharedKeys.v13499, maskMove56), (EN.Certificate.SharedKeys.v13993, maskMove57), (EN.Certificate.SharedKeys.v14791, maskMove47), (EN.Certificate.SharedKeys.v15079, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1135189) 33554432, #[(⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02654, maskMove33), (EN.Certificate.SharedKeys.v05654, maskMove58), (EN.Certificate.SharedKeys.v07658, maskMove51), (EN.Certificate.SharedKeys.v09717, maskMove36), (EN.Certificate.SharedKeys.v10541, maskMove37), (EN.Certificate.SharedKeys.v07836, maskMove59), (EN.Certificate.SharedKeys.v10637, maskMove53), (EN.Certificate.SharedKeys.v12968, maskMove40), (EN.Certificate.SharedKeys.v13732, maskMove41), (EN.Certificate.SharedKeys.v09997, maskMove60), (EN.Certificate.SharedKeys.v13073, maskMove55), (EN.Certificate.SharedKeys.v13531, maskMove44), (EN.Certificate.SharedKeys.v13905, maskMove45), (EN.Certificate.SharedKeys.v11217, maskMove61), (EN.Certificate.SharedKeys.v13993, maskMove57), (EN.Certificate.SharedKeys.v14864, maskMove48), (EN.Certificate.SharedKeys.v15079, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (102633) 67108864, #[(⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02648, maskMove33), (EN.Certificate.SharedKeys.v08257, maskMove62), (EN.Certificate.SharedKeys.v09817, maskMove54), (EN.Certificate.SharedKeys.v09997, maskMove60), (EN.Certificate.SharedKeys.v13073, maskMove55), (EN.Certificate.SharedKeys.v10372, maskMove42), (EN.Certificate.SharedKeys.v11093, maskMove43), (EN.Certificate.SharedKeys.v13531, maskMove44), (EN.Certificate.SharedKeys.v13905, maskMove45), (EN.Certificate.SharedKeys.v10295, maskMove63), (EN.Certificate.SharedKeys.v13499, maskMove56), (EN.Certificate.SharedKeys.v11217, maskMove61), (EN.Certificate.SharedKeys.v13993, maskMove57), (EN.Certificate.SharedKeys.v14664, maskMove46), (EN.Certificate.SharedKeys.v14791, maskMove47), (EN.Certificate.SharedKeys.v14864, maskMove48), (EN.Certificate.SharedKeys.v15079, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-40501) 8388608, #[(⟨5, 221, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02649, maskMove33), (EN.Certificate.SharedKeys.v06251, maskMove64), (EN.Certificate.SharedKeys.v09627, maskMove52), (EN.Certificate.SharedKeys.v07836, maskMove59), (EN.Certificate.SharedKeys.v10637, maskMove53), (EN.Certificate.SharedKeys.v12553, maskMove38), (EN.Certificate.SharedKeys.v12891, maskMove39), (EN.Certificate.SharedKeys.v12968, maskMove40), (EN.Certificate.SharedKeys.v13732, maskMove41), (EN.Certificate.SharedKeys.v10295, maskMove63), (EN.Certificate.SharedKeys.v13499, maskMove56), (EN.Certificate.SharedKeys.v11217, maskMove61), (EN.Certificate.SharedKeys.v13993, maskMove57), (EN.Certificate.SharedKeys.v14664, maskMove46), (EN.Certificate.SharedKeys.v14791, maskMove47), (EN.Certificate.SharedKeys.v14864, maskMove48), (EN.Certificate.SharedKeys.v15079, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2577035) 67108864, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06374, maskMove0), (EN.Certificate.SharedKeys.v16574, maskMove65), (EN.Certificate.SharedKeys.v17346, maskMove66), (EN.Certificate.SharedKeys.v18676, maskMove67), (EN.Certificate.SharedKeys.v19651, maskMove68), (EN.Certificate.SharedKeys.v18729, maskMove69), (EN.Certificate.SharedKeys.v19749, maskMove70), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v23360, maskMove72), (EN.Certificate.SharedKeys.v22214, maskMove73), (EN.Certificate.SharedKeys.v24355, maskMove74), (EN.Certificate.SharedKeys.v25915, maskMove75), (EN.Certificate.SharedKeys.v26891, maskMove76), (EN.Certificate.SharedKeys.v26304, maskMove77), (EN.Certificate.SharedKeys.v27099, maskMove78), (EN.Certificate.SharedKeys.v30580, maskMove79), (EN.Certificate.SharedKeys.v31090, maskMove80), (EN.Certificate.SharedKeys.v25183, maskMove2), (EN.Certificate.SharedKeys.v25381, maskMove4), (EN.Certificate.SharedKeys.v28353, maskMove6), (EN.Certificate.SharedKeys.v29024, maskMove8), (EN.Certificate.SharedKeys.v28569, maskMove10), (EN.Certificate.SharedKeys.v29250, maskMove12), (EN.Certificate.SharedKeys.v31468, maskMove14), (EN.Certificate.SharedKeys.v31842, maskMove16), (EN.Certificate.SharedKeys.v32205, maskMove18), (EN.Certificate.SharedKeys.v32703, maskMove20), (EN.Certificate.SharedKeys.v33156, maskMove22), (EN.Certificate.SharedKeys.v33300, maskMove24), (EN.Certificate.SharedKeys.v33369, maskMove26), (EN.Certificate.SharedKeys.v33513, maskMove28), (EN.Certificate.SharedKeys.v33657, maskMove30), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (5105727) 67108864, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06373, maskMove0), (EN.Certificate.SharedKeys.v16942, maskMove81), (EN.Certificate.SharedKeys.v17346, maskMove66), (EN.Certificate.SharedKeys.v19459, maskMove82), (EN.Certificate.SharedKeys.v19651, maskMove68), (EN.Certificate.SharedKeys.v19532, maskMove83), (EN.Certificate.SharedKeys.v19749, maskMove70), (EN.Certificate.SharedKeys.v23269, maskMove84), (EN.Certificate.SharedKeys.v23360, maskMove72), (EN.Certificate.SharedKeys.v24227, maskMove85), (EN.Certificate.SharedKeys.v24355, maskMove74), (EN.Certificate.SharedKeys.v26638, maskMove86), (EN.Certificate.SharedKeys.v26891, maskMove76), (EN.Certificate.SharedKeys.v27000, maskMove87), (EN.Certificate.SharedKeys.v27099, maskMove78), (EN.Certificate.SharedKeys.v31009, maskMove88), (EN.Certificate.SharedKeys.v31090, maskMove80), (EN.Certificate.SharedKeys.v24904, maskMove3), (EN.Certificate.SharedKeys.v25381, maskMove4), (EN.Certificate.SharedKeys.v27833, maskMove7), (EN.Certificate.SharedKeys.v29024, maskMove8), (EN.Certificate.SharedKeys.v29118, maskMove11), (EN.Certificate.SharedKeys.v29250, maskMove12), (EN.Certificate.SharedKeys.v31761, maskMove15), (EN.Certificate.SharedKeys.v31842, maskMove16), (EN.Certificate.SharedKeys.v32637, maskMove19), (EN.Certificate.SharedKeys.v32703, maskMove20), (EN.Certificate.SharedKeys.v33222, maskMove23), (EN.Certificate.SharedKeys.v33300, maskMove24), (EN.Certificate.SharedKeys.v33435, maskMove27), (EN.Certificate.SharedKeys.v33513, maskMove28), (EN.Certificate.SharedKeys.v33735, maskMove31), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-121543) 2097152, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06372, maskMove0), (EN.Certificate.SharedKeys.v18053, maskMove89), (EN.Certificate.SharedKeys.v18676, maskMove67), (EN.Certificate.SharedKeys.v19459, maskMove82), (EN.Certificate.SharedKeys.v19651, maskMove68), (EN.Certificate.SharedKeys.v22740, maskMove90), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v23269, maskMove84), (EN.Certificate.SharedKeys.v23360, maskMove72), (EN.Certificate.SharedKeys.v24794, maskMove91), (EN.Certificate.SharedKeys.v25915, maskMove75), (EN.Certificate.SharedKeys.v26638, maskMove86), (EN.Certificate.SharedKeys.v26891, maskMove76), (EN.Certificate.SharedKeys.v30511, maskMove92), (EN.Certificate.SharedKeys.v30580, maskMove79), (EN.Certificate.SharedKeys.v31009, maskMove88), (EN.Certificate.SharedKeys.v31090, maskMove80), (EN.Certificate.SharedKeys.v27496, maskMove5), (EN.Certificate.SharedKeys.v28353, maskMove6), (EN.Certificate.SharedKeys.v27833, maskMove7), (EN.Certificate.SharedKeys.v29024, maskMove8), (EN.Certificate.SharedKeys.v31399, maskMove13), (EN.Certificate.SharedKeys.v31468, maskMove14), (EN.Certificate.SharedKeys.v31761, maskMove15), (EN.Certificate.SharedKeys.v31842, maskMove16), (EN.Certificate.SharedKeys.v33114, maskMove21), (EN.Certificate.SharedKeys.v33156, maskMove22), (EN.Certificate.SharedKeys.v33222, maskMove23), (EN.Certificate.SharedKeys.v33300, maskMove24), (EN.Certificate.SharedKeys.v33579, maskMove29), (EN.Certificate.SharedKeys.v33657, maskMove30), (EN.Certificate.SharedKeys.v33735, maskMove31), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1813) 262144, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06371, maskMove0), (EN.Certificate.SharedKeys.v18456, maskMove93), (EN.Certificate.SharedKeys.v18729, maskMove69), (EN.Certificate.SharedKeys.v19532, maskMove83), (EN.Certificate.SharedKeys.v19749, maskMove70), (EN.Certificate.SharedKeys.v22740, maskMove90), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v23269, maskMove84), (EN.Certificate.SharedKeys.v23360, maskMove72), (EN.Certificate.SharedKeys.v26088, maskMove94), (EN.Certificate.SharedKeys.v26304, maskMove77), (EN.Certificate.SharedKeys.v27000, maskMove87), (EN.Certificate.SharedKeys.v27099, maskMove78), (EN.Certificate.SharedKeys.v30511, maskMove92), (EN.Certificate.SharedKeys.v30580, maskMove79), (EN.Certificate.SharedKeys.v31009, maskMove88), (EN.Certificate.SharedKeys.v31090, maskMove80), (EN.Certificate.SharedKeys.v28459, maskMove9), (EN.Certificate.SharedKeys.v28569, maskMove10), (EN.Certificate.SharedKeys.v29118, maskMove11), (EN.Certificate.SharedKeys.v29250, maskMove12), (EN.Certificate.SharedKeys.v31399, maskMove13), (EN.Certificate.SharedKeys.v31468, maskMove14), (EN.Certificate.SharedKeys.v31761, maskMove15), (EN.Certificate.SharedKeys.v31842, maskMove16), (EN.Certificate.SharedKeys.v33331, maskMove25), (EN.Certificate.SharedKeys.v33369, maskMove26), (EN.Certificate.SharedKeys.v33435, maskMove27), (EN.Certificate.SharedKeys.v33513, maskMove28), (EN.Certificate.SharedKeys.v33579, maskMove29), (EN.Certificate.SharedKeys.v33657, maskMove30), (EN.Certificate.SharedKeys.v33735, maskMove31), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4091795) 67108864, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06370, maskMove0), (EN.Certificate.SharedKeys.v21812, maskMove95), (EN.Certificate.SharedKeys.v22214, maskMove73), (EN.Certificate.SharedKeys.v24227, maskMove85), (EN.Certificate.SharedKeys.v24355, maskMove74), (EN.Certificate.SharedKeys.v24794, maskMove91), (EN.Certificate.SharedKeys.v25915, maskMove75), (EN.Certificate.SharedKeys.v26638, maskMove86), (EN.Certificate.SharedKeys.v26891, maskMove76), (EN.Certificate.SharedKeys.v26088, maskMove94), (EN.Certificate.SharedKeys.v26304, maskMove77), (EN.Certificate.SharedKeys.v27000, maskMove87), (EN.Certificate.SharedKeys.v27099, maskMove78), (EN.Certificate.SharedKeys.v30511, maskMove92), (EN.Certificate.SharedKeys.v30580, maskMove79), (EN.Certificate.SharedKeys.v31009, maskMove88), (EN.Certificate.SharedKeys.v31090, maskMove80), (EN.Certificate.SharedKeys.v32136, maskMove96), (EN.Certificate.SharedKeys.v32205, maskMove18), (EN.Certificate.SharedKeys.v32637, maskMove19), (EN.Certificate.SharedKeys.v32703, maskMove20), (EN.Certificate.SharedKeys.v33114, maskMove21), (EN.Certificate.SharedKeys.v33156, maskMove22), (EN.Certificate.SharedKeys.v33222, maskMove23), (EN.Certificate.SharedKeys.v33300, maskMove24), (EN.Certificate.SharedKeys.v33331, maskMove25), (EN.Certificate.SharedKeys.v33369, maskMove26), (EN.Certificate.SharedKeys.v33435, maskMove27), (EN.Certificate.SharedKeys.v33513, maskMove28), (EN.Certificate.SharedKeys.v33579, maskMove29), (EN.Certificate.SharedKeys.v33657, maskMove30), (EN.Certificate.SharedKeys.v33735, maskMove31), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 4 ⟨762, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-990717) 8388608, #[(⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06369, maskMove0), (EN.Certificate.SharedKeys.v24684, maskMove1), (EN.Certificate.SharedKeys.v25183, maskMove2), (EN.Certificate.SharedKeys.v24904, maskMove3), (EN.Certificate.SharedKeys.v25381, maskMove4), (EN.Certificate.SharedKeys.v27496, maskMove5), (EN.Certificate.SharedKeys.v28353, maskMove6), (EN.Certificate.SharedKeys.v27833, maskMove7), (EN.Certificate.SharedKeys.v29024, maskMove8), (EN.Certificate.SharedKeys.v28459, maskMove9), (EN.Certificate.SharedKeys.v28569, maskMove10), (EN.Certificate.SharedKeys.v29118, maskMove11), (EN.Certificate.SharedKeys.v29250, maskMove12), (EN.Certificate.SharedKeys.v31399, maskMove13), (EN.Certificate.SharedKeys.v31468, maskMove14), (EN.Certificate.SharedKeys.v31761, maskMove15), (EN.Certificate.SharedKeys.v31842, maskMove16), (EN.Certificate.SharedKeys.v32136, maskMove96), (EN.Certificate.SharedKeys.v32205, maskMove18), (EN.Certificate.SharedKeys.v32637, maskMove19), (EN.Certificate.SharedKeys.v32703, maskMove20), (EN.Certificate.SharedKeys.v33114, maskMove21), (EN.Certificate.SharedKeys.v33156, maskMove22), (EN.Certificate.SharedKeys.v33222, maskMove23), (EN.Certificate.SharedKeys.v33300, maskMove24), (EN.Certificate.SharedKeys.v33331, maskMove25), (EN.Certificate.SharedKeys.v33369, maskMove26), (EN.Certificate.SharedKeys.v33435, maskMove27), (EN.Certificate.SharedKeys.v33513, maskMove28), (EN.Certificate.SharedKeys.v33579, maskMove29), (EN.Certificate.SharedKeys.v33657, maskMove30), (EN.Certificate.SharedKeys.v33735, maskMove31), (EN.Certificate.SharedKeys.v33826, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-919231) 33554432, #[(⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 762, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02743, maskMove33), (EN.Certificate.SharedKeys.v06381, maskMove64), (EN.Certificate.SharedKeys.v09704, maskMove52), (EN.Certificate.SharedKeys.v07779, maskMove97), (EN.Certificate.SharedKeys.v10604, maskMove53), (EN.Certificate.SharedKeys.v12576, maskMove38), (EN.Certificate.SharedKeys.v12943, maskMove98), (EN.Certificate.SharedKeys.v12944, maskMove99), (EN.Certificate.SharedKeys.v13778, maskMove41), (EN.Certificate.SharedKeys.v10365, maskMove63), (EN.Certificate.SharedKeys.v13557, maskMove100), (EN.Certificate.SharedKeys.v11113, maskMove61), (EN.Certificate.SharedKeys.v13931, maskMove57), (EN.Certificate.SharedKeys.v14657, maskMove101), (EN.Certificate.SharedKeys.v14820, maskMove47), (EN.Certificate.SharedKeys.v14823, maskMove102), (EN.Certificate.SharedKeys.v15111, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-729781) 67108864, #[(⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02747, maskMove33), (EN.Certificate.SharedKeys.v05606, maskMove58), (EN.Certificate.SharedKeys.v07694, maskMove51), (EN.Certificate.SharedKeys.v09702, maskMove103), (EN.Certificate.SharedKeys.v10602, maskMove37), (EN.Certificate.SharedKeys.v07779, maskMove97), (EN.Certificate.SharedKeys.v10604, maskMove53), (EN.Certificate.SharedKeys.v12944, maskMove99), (EN.Certificate.SharedKeys.v13778, maskMove41), (EN.Certificate.SharedKeys.v09831, maskMove60), (EN.Certificate.SharedKeys.v13090, maskMove55), (EN.Certificate.SharedKeys.v13553, maskMove44), (EN.Certificate.SharedKeys.v13927, maskMove45), (EN.Certificate.SharedKeys.v11113, maskMove61), (EN.Certificate.SharedKeys.v13931, maskMove57), (EN.Certificate.SharedKeys.v14823, maskMove102), (EN.Certificate.SharedKeys.v15111, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-35545) 8388608, #[(⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02748, maskMove104), (EN.Certificate.SharedKeys.v05605, maskMove50), (EN.Certificate.SharedKeys.v07694, maskMove51), (EN.Certificate.SharedKeys.v07776, maskMove105), (EN.Certificate.SharedKeys.v10602, maskMove37), (EN.Certificate.SharedKeys.v09704, maskMove52), (EN.Certificate.SharedKeys.v10604, maskMove53), (EN.Certificate.SharedKeys.v12943, maskMove98), (EN.Certificate.SharedKeys.v13778, maskMove41), (EN.Certificate.SharedKeys.v09829, maskMove54), (EN.Certificate.SharedKeys.v13090, maskMove55), (EN.Certificate.SharedKeys.v11109, maskMove43), (EN.Certificate.SharedKeys.v13927, maskMove45), (EN.Certificate.SharedKeys.v13557, maskMove100), (EN.Certificate.SharedKeys.v13931, maskMove57), (EN.Certificate.SharedKeys.v14820, maskMove47), (EN.Certificate.SharedKeys.v15111, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (165497) 33554432, #[(⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02742, maskMove33), (EN.Certificate.SharedKeys.v08236, maskMove62), (EN.Certificate.SharedKeys.v09829, maskMove54), (EN.Certificate.SharedKeys.v09831, maskMove60), (EN.Certificate.SharedKeys.v13090, maskMove55), (EN.Certificate.SharedKeys.v10361, maskMove106), (EN.Certificate.SharedKeys.v11109, maskMove43), (EN.Certificate.SharedKeys.v13553, maskMove44), (EN.Certificate.SharedKeys.v13927, maskMove45), (EN.Certificate.SharedKeys.v10365, maskMove63), (EN.Certificate.SharedKeys.v13557, maskMove100), (EN.Certificate.SharedKeys.v11113, maskMove61), (EN.Certificate.SharedKeys.v13931, maskMove57), (EN.Certificate.SharedKeys.v14657, maskMove101), (EN.Certificate.SharedKeys.v14820, maskMove47), (EN.Certificate.SharedKeys.v14823, maskMove102), (EN.Certificate.SharedKeys.v15111, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07280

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
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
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
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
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
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1707514
  destination := 48827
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
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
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
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (214943) 67108864, #[(⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02744, maskMove0), (EN.Certificate.SharedKeys.v06377, maskMove1), (EN.Certificate.SharedKeys.v07776, maskMove2), (EN.Certificate.SharedKeys.v09702, maskMove3), (EN.Certificate.SharedKeys.v10602, maskMove4), (EN.Certificate.SharedKeys.v12576, maskMove5), (EN.Certificate.SharedKeys.v12943, maskMove6), (EN.Certificate.SharedKeys.v12944, maskMove7), (EN.Certificate.SharedKeys.v13778, maskMove8), (EN.Certificate.SharedKeys.v10361, maskMove9), (EN.Certificate.SharedKeys.v11109, maskMove10), (EN.Certificate.SharedKeys.v13553, maskMove11), (EN.Certificate.SharedKeys.v13927, maskMove12), (EN.Certificate.SharedKeys.v14657, maskMove13), (EN.Certificate.SharedKeys.v14820, maskMove14), (EN.Certificate.SharedKeys.v14823, maskMove15), (EN.Certificate.SharedKeys.v15111, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-506303) 33554432, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06381, maskMove17), (EN.Certificate.SharedKeys.v16575, maskMove18), (EN.Certificate.SharedKeys.v17347, maskMove19), (EN.Certificate.SharedKeys.v18670, maskMove20), (EN.Certificate.SharedKeys.v19653, maskMove21), (EN.Certificate.SharedKeys.v18728, maskMove22), (EN.Certificate.SharedKeys.v19750, maskMove23), (EN.Certificate.SharedKeys.v22997, maskMove24), (EN.Certificate.SharedKeys.v23362, maskMove25), (EN.Certificate.SharedKeys.v22224, maskMove26), (EN.Certificate.SharedKeys.v24359, maskMove27), (EN.Certificate.SharedKeys.v25912, maskMove28), (EN.Certificate.SharedKeys.v26897, maskMove29), (EN.Certificate.SharedKeys.v26305, maskMove30), (EN.Certificate.SharedKeys.v27102, maskMove31), (EN.Certificate.SharedKeys.v30581, maskMove32), (EN.Certificate.SharedKeys.v31091, maskMove33), (EN.Certificate.SharedKeys.v25185, maskMove34), (EN.Certificate.SharedKeys.v25384, maskMove35), (EN.Certificate.SharedKeys.v28356, maskMove36), (EN.Certificate.SharedKeys.v29028, maskMove37), (EN.Certificate.SharedKeys.v28572, maskMove38), (EN.Certificate.SharedKeys.v29253, maskMove39), (EN.Certificate.SharedKeys.v31469, maskMove40), (EN.Certificate.SharedKeys.v31843, maskMove41), (EN.Certificate.SharedKeys.v32206, maskMove42), (EN.Certificate.SharedKeys.v32704, maskMove43), (EN.Certificate.SharedKeys.v33157, maskMove44), (EN.Certificate.SharedKeys.v33301, maskMove45), (EN.Certificate.SharedKeys.v33370, maskMove46), (EN.Certificate.SharedKeys.v33514, maskMove47), (EN.Certificate.SharedKeys.v33658, maskMove48), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (6717) 8388608, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06380, maskMove17), (EN.Certificate.SharedKeys.v16947, maskMove50), (EN.Certificate.SharedKeys.v17347, maskMove19), (EN.Certificate.SharedKeys.v19460, maskMove51), (EN.Certificate.SharedKeys.v19653, maskMove21), (EN.Certificate.SharedKeys.v19533, maskMove52), (EN.Certificate.SharedKeys.v19750, maskMove23), (EN.Certificate.SharedKeys.v23270, maskMove53), (EN.Certificate.SharedKeys.v23362, maskMove25), (EN.Certificate.SharedKeys.v24234, maskMove54), (EN.Certificate.SharedKeys.v24359, maskMove27), (EN.Certificate.SharedKeys.v26644, maskMove55), (EN.Certificate.SharedKeys.v26897, maskMove29), (EN.Certificate.SharedKeys.v27003, maskMove56), (EN.Certificate.SharedKeys.v27102, maskMove31), (EN.Certificate.SharedKeys.v31012, maskMove57), (EN.Certificate.SharedKeys.v31091, maskMove33), (EN.Certificate.SharedKeys.v24908, maskMove58), (EN.Certificate.SharedKeys.v25384, maskMove35), (EN.Certificate.SharedKeys.v27838, maskMove59), (EN.Certificate.SharedKeys.v29028, maskMove37), (EN.Certificate.SharedKeys.v29121, maskMove60), (EN.Certificate.SharedKeys.v29253, maskMove39), (EN.Certificate.SharedKeys.v31764, maskMove61), (EN.Certificate.SharedKeys.v31843, maskMove41), (EN.Certificate.SharedKeys.v32638, maskMove62), (EN.Certificate.SharedKeys.v32704, maskMove43), (EN.Certificate.SharedKeys.v33223, maskMove63), (EN.Certificate.SharedKeys.v33301, maskMove45), (EN.Certificate.SharedKeys.v33436, maskMove64), (EN.Certificate.SharedKeys.v33514, maskMove47), (EN.Certificate.SharedKeys.v33736, maskMove65), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-331249) 8388608, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06379, maskMove17), (EN.Certificate.SharedKeys.v18039, maskMove66), (EN.Certificate.SharedKeys.v18670, maskMove20), (EN.Certificate.SharedKeys.v19460, maskMove51), (EN.Certificate.SharedKeys.v19653, maskMove21), (EN.Certificate.SharedKeys.v22741, maskMove67), (EN.Certificate.SharedKeys.v22997, maskMove24), (EN.Certificate.SharedKeys.v23270, maskMove53), (EN.Certificate.SharedKeys.v23362, maskMove25), (EN.Certificate.SharedKeys.v24779, maskMove68), (EN.Certificate.SharedKeys.v25912, maskMove28), (EN.Certificate.SharedKeys.v26644, maskMove55), (EN.Certificate.SharedKeys.v26897, maskMove29), (EN.Certificate.SharedKeys.v30514, maskMove69), (EN.Certificate.SharedKeys.v30581, maskMove32), (EN.Certificate.SharedKeys.v31012, maskMove57), (EN.Certificate.SharedKeys.v31091, maskMove33), (EN.Certificate.SharedKeys.v27491, maskMove70), (EN.Certificate.SharedKeys.v28356, maskMove36), (EN.Certificate.SharedKeys.v27838, maskMove59), (EN.Certificate.SharedKeys.v29028, maskMove37), (EN.Certificate.SharedKeys.v31402, maskMove71), (EN.Certificate.SharedKeys.v31469, maskMove40), (EN.Certificate.SharedKeys.v31764, maskMove61), (EN.Certificate.SharedKeys.v31843, maskMove41), (EN.Certificate.SharedKeys.v33115, maskMove72), (EN.Certificate.SharedKeys.v33157, maskMove44), (EN.Certificate.SharedKeys.v33223, maskMove63), (EN.Certificate.SharedKeys.v33301, maskMove45), (EN.Certificate.SharedKeys.v33580, maskMove73), (EN.Certificate.SharedKeys.v33658, maskMove48), (EN.Certificate.SharedKeys.v33736, maskMove65), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (2405221) 67108864, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06378, maskMove17), (EN.Certificate.SharedKeys.v18453, maskMove74), (EN.Certificate.SharedKeys.v18728, maskMove22), (EN.Certificate.SharedKeys.v19533, maskMove52), (EN.Certificate.SharedKeys.v19750, maskMove23), (EN.Certificate.SharedKeys.v22741, maskMove67), (EN.Certificate.SharedKeys.v22997, maskMove24), (EN.Certificate.SharedKeys.v23270, maskMove53), (EN.Certificate.SharedKeys.v23362, maskMove25), (EN.Certificate.SharedKeys.v26087, maskMove75), (EN.Certificate.SharedKeys.v26305, maskMove30), (EN.Certificate.SharedKeys.v27003, maskMove56), (EN.Certificate.SharedKeys.v27102, maskMove31), (EN.Certificate.SharedKeys.v30514, maskMove69), (EN.Certificate.SharedKeys.v30581, maskMove32), (EN.Certificate.SharedKeys.v31012, maskMove57), (EN.Certificate.SharedKeys.v31091, maskMove33), (EN.Certificate.SharedKeys.v28462, maskMove76), (EN.Certificate.SharedKeys.v28572, maskMove38), (EN.Certificate.SharedKeys.v29121, maskMove60), (EN.Certificate.SharedKeys.v29253, maskMove39), (EN.Certificate.SharedKeys.v31402, maskMove71), (EN.Certificate.SharedKeys.v31469, maskMove40), (EN.Certificate.SharedKeys.v31764, maskMove61), (EN.Certificate.SharedKeys.v31843, maskMove41), (EN.Certificate.SharedKeys.v33332, maskMove77), (EN.Certificate.SharedKeys.v33370, maskMove46), (EN.Certificate.SharedKeys.v33436, maskMove64), (EN.Certificate.SharedKeys.v33514, maskMove47), (EN.Certificate.SharedKeys.v33580, maskMove73), (EN.Certificate.SharedKeys.v33658, maskMove48), (EN.Certificate.SharedKeys.v33736, maskMove65), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-513911) 33554432, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39525, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06377, maskMove17), (EN.Certificate.SharedKeys.v21821, maskMove78), (EN.Certificate.SharedKeys.v22224, maskMove26), (EN.Certificate.SharedKeys.v24234, maskMove54), (EN.Certificate.SharedKeys.v24359, maskMove27), (EN.Certificate.SharedKeys.v24779, maskMove68), (EN.Certificate.SharedKeys.v25912, maskMove28), (EN.Certificate.SharedKeys.v26644, maskMove55), (EN.Certificate.SharedKeys.v26897, maskMove29), (EN.Certificate.SharedKeys.v26087, maskMove75), (EN.Certificate.SharedKeys.v26305, maskMove30), (EN.Certificate.SharedKeys.v27003, maskMove56), (EN.Certificate.SharedKeys.v27102, maskMove31), (EN.Certificate.SharedKeys.v30514, maskMove69), (EN.Certificate.SharedKeys.v30581, maskMove32), (EN.Certificate.SharedKeys.v31012, maskMove57), (EN.Certificate.SharedKeys.v31091, maskMove33), (EN.Certificate.SharedKeys.v32154, maskMove79), (EN.Certificate.SharedKeys.v32206, maskMove42), (EN.Certificate.SharedKeys.v32638, maskMove62), (EN.Certificate.SharedKeys.v32704, maskMove43), (EN.Certificate.SharedKeys.v33115, maskMove72), (EN.Certificate.SharedKeys.v33157, maskMove44), (EN.Certificate.SharedKeys.v33223, maskMove63), (EN.Certificate.SharedKeys.v33301, maskMove45), (EN.Certificate.SharedKeys.v33332, maskMove77), (EN.Certificate.SharedKeys.v33370, maskMove46), (EN.Certificate.SharedKeys.v33436, maskMove64), (EN.Certificate.SharedKeys.v33514, maskMove47), (EN.Certificate.SharedKeys.v33580, maskMove73), (EN.Certificate.SharedKeys.v33658, maskMove48), (EN.Certificate.SharedKeys.v33736, maskMove65), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (450267) 16777216, #[(⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42220, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06376, maskMove17), (EN.Certificate.SharedKeys.v24689, maskMove80), (EN.Certificate.SharedKeys.v25185, maskMove34), (EN.Certificate.SharedKeys.v24908, maskMove58), (EN.Certificate.SharedKeys.v25384, maskMove35), (EN.Certificate.SharedKeys.v27491, maskMove70), (EN.Certificate.SharedKeys.v28356, maskMove36), (EN.Certificate.SharedKeys.v27838, maskMove59), (EN.Certificate.SharedKeys.v29028, maskMove37), (EN.Certificate.SharedKeys.v28462, maskMove76), (EN.Certificate.SharedKeys.v28572, maskMove38), (EN.Certificate.SharedKeys.v29121, maskMove60), (EN.Certificate.SharedKeys.v29253, maskMove39), (EN.Certificate.SharedKeys.v31402, maskMove71), (EN.Certificate.SharedKeys.v31469, maskMove40), (EN.Certificate.SharedKeys.v31764, maskMove61), (EN.Certificate.SharedKeys.v31843, maskMove41), (EN.Certificate.SharedKeys.v32154, maskMove79), (EN.Certificate.SharedKeys.v32206, maskMove42), (EN.Certificate.SharedKeys.v32638, maskMove62), (EN.Certificate.SharedKeys.v32704, maskMove43), (EN.Certificate.SharedKeys.v33115, maskMove72), (EN.Certificate.SharedKeys.v33157, maskMove44), (EN.Certificate.SharedKeys.v33223, maskMove63), (EN.Certificate.SharedKeys.v33301, maskMove45), (EN.Certificate.SharedKeys.v33332, maskMove77), (EN.Certificate.SharedKeys.v33370, maskMove46), (EN.Certificate.SharedKeys.v33436, maskMove64), (EN.Certificate.SharedKeys.v33514, maskMove47), (EN.Certificate.SharedKeys.v33580, maskMove73), (EN.Certificate.SharedKeys.v33658, maskMove48), (EN.Certificate.SharedKeys.v33736, maskMove65), (EN.Certificate.SharedKeys.v33827, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-255213) 16777216, #[(⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02629, maskMove0), (EN.Certificate.SharedKeys.v06388, maskMove1), (EN.Certificate.SharedKeys.v07786, maskMove81), (EN.Certificate.SharedKeys.v09710, maskMove82), (EN.Certificate.SharedKeys.v10534, maskMove4), (EN.Certificate.SharedKeys.v12548, maskMove5), (EN.Certificate.SharedKeys.v12878, maskMove83), (EN.Certificate.SharedKeys.v12962, maskMove84), (EN.Certificate.SharedKeys.v13725, maskMove8), (EN.Certificate.SharedKeys.v10405, maskMove85), (EN.Certificate.SharedKeys.v11174, maskMove10), (EN.Certificate.SharedKeys.v13571, maskMove11), (EN.Certificate.SharedKeys.v13937, maskMove12), (EN.Certificate.SharedKeys.v14680, maskMove86), (EN.Certificate.SharedKeys.v14830, maskMove14), (EN.Certificate.SharedKeys.v14859, maskMove15), (EN.Certificate.SharedKeys.v15072, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3317787) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02638, maskMove0), (EN.Certificate.SharedKeys.v05543, maskMove87), (EN.Certificate.SharedKeys.v07651, maskMove88), (EN.Certificate.SharedKeys.v07786, maskMove81), (EN.Certificate.SharedKeys.v10534, maskMove4), (EN.Certificate.SharedKeys.v09615, maskMove89), (EN.Certificate.SharedKeys.v10623, maskMove90), (EN.Certificate.SharedKeys.v12878, maskMove83), (EN.Certificate.SharedKeys.v13725, maskMove8), (EN.Certificate.SharedKeys.v09908, maskMove91), (EN.Certificate.SharedKeys.v13109, maskMove92), (EN.Certificate.SharedKeys.v11174, maskMove10), (EN.Certificate.SharedKeys.v13937, maskMove12), (EN.Certificate.SharedKeys.v13459, maskMove93), (EN.Certificate.SharedKeys.v13966, maskMove94), (EN.Certificate.SharedKeys.v14830, maskMove14), (EN.Certificate.SharedKeys.v15072, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4148965) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02633, maskMove0), (EN.Certificate.SharedKeys.v05647, maskMove95), (EN.Certificate.SharedKeys.v07651, maskMove88), (EN.Certificate.SharedKeys.v09710, maskMove82), (EN.Certificate.SharedKeys.v10534, maskMove4), (EN.Certificate.SharedKeys.v07823, maskMove96), (EN.Certificate.SharedKeys.v10623, maskMove90), (EN.Certificate.SharedKeys.v12962, maskMove84), (EN.Certificate.SharedKeys.v13725, maskMove8), (EN.Certificate.SharedKeys.v10032, maskMove97), (EN.Certificate.SharedKeys.v13109, maskMove92), (EN.Certificate.SharedKeys.v13571, maskMove11), (EN.Certificate.SharedKeys.v13937, maskMove12), (EN.Certificate.SharedKeys.v11197, maskMove98), (EN.Certificate.SharedKeys.v13966, maskMove94), (EN.Certificate.SharedKeys.v14859, maskMove15), (EN.Certificate.SharedKeys.v15072, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-172365) 4194304, #[(⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02627, maskMove0), (EN.Certificate.SharedKeys.v08317, maskMove99), (EN.Certificate.SharedKeys.v09908, maskMove91), (EN.Certificate.SharedKeys.v10032, maskMove97), (EN.Certificate.SharedKeys.v13109, maskMove92), (EN.Certificate.SharedKeys.v10405, maskMove85), (EN.Certificate.SharedKeys.v11174, maskMove10), (EN.Certificate.SharedKeys.v13571, maskMove11), (EN.Certificate.SharedKeys.v13937, maskMove12), (EN.Certificate.SharedKeys.v10277, maskMove100), (EN.Certificate.SharedKeys.v13459, maskMove93), (EN.Certificate.SharedKeys.v11197, maskMove98), (EN.Certificate.SharedKeys.v13966, maskMove94), (EN.Certificate.SharedKeys.v14680, maskMove86), (EN.Certificate.SharedKeys.v14830, maskMove14), (EN.Certificate.SharedKeys.v14859, maskMove15), (EN.Certificate.SharedKeys.v15072, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (4817) 1048576, #[(⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02628, maskMove0), (EN.Certificate.SharedKeys.v06209, maskMove101), (EN.Certificate.SharedKeys.v09615, maskMove89), (EN.Certificate.SharedKeys.v07823, maskMove96), (EN.Certificate.SharedKeys.v10623, maskMove90), (EN.Certificate.SharedKeys.v12548, maskMove5), (EN.Certificate.SharedKeys.v12878, maskMove83), (EN.Certificate.SharedKeys.v12962, maskMove84), (EN.Certificate.SharedKeys.v13725, maskMove8), (EN.Certificate.SharedKeys.v10277, maskMove100), (EN.Certificate.SharedKeys.v13459, maskMove93), (EN.Certificate.SharedKeys.v11197, maskMove98), (EN.Certificate.SharedKeys.v13966, maskMove94), (EN.Certificate.SharedKeys.v14680, maskMove86), (EN.Certificate.SharedKeys.v14830, maskMove14), (EN.Certificate.SharedKeys.v14859, maskMove15), (EN.Certificate.SharedKeys.v15072, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-4425373) 67108864, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06388, maskMove17), (EN.Certificate.SharedKeys.v16576, maskMove18), (EN.Certificate.SharedKeys.v17348, maskMove19), (EN.Certificate.SharedKeys.v18677, maskMove20), (EN.Certificate.SharedKeys.v19654, maskMove21), (EN.Certificate.SharedKeys.v18734, maskMove102), (EN.Certificate.SharedKeys.v19756, maskMove23), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v23363, maskMove25), (EN.Certificate.SharedKeys.v22211, maskMove26), (EN.Certificate.SharedKeys.v24353, maskMove27), (EN.Certificate.SharedKeys.v25914, maskMove28), (EN.Certificate.SharedKeys.v26890, maskMove29), (EN.Certificate.SharedKeys.v26307, maskMove103), (EN.Certificate.SharedKeys.v27108, maskMove31), (EN.Certificate.SharedKeys.v30582, maskMove32), (EN.Certificate.SharedKeys.v31092, maskMove33), (EN.Certificate.SharedKeys.v25186, maskMove34), (EN.Certificate.SharedKeys.v25386, maskMove35), (EN.Certificate.SharedKeys.v28357, maskMove36), (EN.Certificate.SharedKeys.v29030, maskMove37), (EN.Certificate.SharedKeys.v28578, maskMove38), (EN.Certificate.SharedKeys.v29259, maskMove39), (EN.Certificate.SharedKeys.v31470, maskMove40), (EN.Certificate.SharedKeys.v31844, maskMove41), (EN.Certificate.SharedKeys.v32207, maskMove42), (EN.Certificate.SharedKeys.v32705, maskMove43), (EN.Certificate.SharedKeys.v33158, maskMove44), (EN.Certificate.SharedKeys.v33302, maskMove45), (EN.Certificate.SharedKeys.v33371, maskMove46), (EN.Certificate.SharedKeys.v33515, maskMove47), (EN.Certificate.SharedKeys.v33659, maskMove48), (EN.Certificate.SharedKeys.v33828, maskMove49)]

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
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1470273) 67108864, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06387, maskMove17), (EN.Certificate.SharedKeys.v16948, maskMove50), (EN.Certificate.SharedKeys.v17348, maskMove19), (EN.Certificate.SharedKeys.v19462, maskMove51), (EN.Certificate.SharedKeys.v19654, maskMove21), (EN.Certificate.SharedKeys.v19544, maskMove52), (EN.Certificate.SharedKeys.v19756, maskMove23), (EN.Certificate.SharedKeys.v23273, maskMove53), (EN.Certificate.SharedKeys.v23363, maskMove25), (EN.Certificate.SharedKeys.v24225, maskMove54), (EN.Certificate.SharedKeys.v24353, maskMove27), (EN.Certificate.SharedKeys.v26637, maskMove55), (EN.Certificate.SharedKeys.v26890, maskMove29), (EN.Certificate.SharedKeys.v27005, maskMove56), (EN.Certificate.SharedKeys.v27108, maskMove31), (EN.Certificate.SharedKeys.v31013, maskMove57), (EN.Certificate.SharedKeys.v31092, maskMove33), (EN.Certificate.SharedKeys.v24910, maskMove58), (EN.Certificate.SharedKeys.v25386, maskMove35), (EN.Certificate.SharedKeys.v27840, maskMove59), (EN.Certificate.SharedKeys.v29030, maskMove37), (EN.Certificate.SharedKeys.v29127, maskMove60), (EN.Certificate.SharedKeys.v29259, maskMove39), (EN.Certificate.SharedKeys.v31765, maskMove61), (EN.Certificate.SharedKeys.v31844, maskMove41), (EN.Certificate.SharedKeys.v32639, maskMove62), (EN.Certificate.SharedKeys.v32705, maskMove43), (EN.Certificate.SharedKeys.v33224, maskMove63), (EN.Certificate.SharedKeys.v33302, maskMove45), (EN.Certificate.SharedKeys.v33437, maskMove64), (EN.Certificate.SharedKeys.v33515, maskMove47), (EN.Certificate.SharedKeys.v33737, maskMove65), (EN.Certificate.SharedKeys.v33828, maskMove49)]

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
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3751539) 67108864, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06386, maskMove17), (EN.Certificate.SharedKeys.v18052, maskMove66), (EN.Certificate.SharedKeys.v18677, maskMove20), (EN.Certificate.SharedKeys.v19462, maskMove51), (EN.Certificate.SharedKeys.v19654, maskMove21), (EN.Certificate.SharedKeys.v22744, maskMove67), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v23273, maskMove53), (EN.Certificate.SharedKeys.v23363, maskMove25), (EN.Certificate.SharedKeys.v24791, maskMove68), (EN.Certificate.SharedKeys.v25914, maskMove28), (EN.Certificate.SharedKeys.v26637, maskMove55), (EN.Certificate.SharedKeys.v26890, maskMove29), (EN.Certificate.SharedKeys.v30515, maskMove69), (EN.Certificate.SharedKeys.v30582, maskMove32), (EN.Certificate.SharedKeys.v31013, maskMove57), (EN.Certificate.SharedKeys.v31092, maskMove33), (EN.Certificate.SharedKeys.v27495, maskMove70), (EN.Certificate.SharedKeys.v28357, maskMove36), (EN.Certificate.SharedKeys.v27840, maskMove59), (EN.Certificate.SharedKeys.v29030, maskMove37), (EN.Certificate.SharedKeys.v31403, maskMove71), (EN.Certificate.SharedKeys.v31470, maskMove40), (EN.Certificate.SharedKeys.v31765, maskMove61), (EN.Certificate.SharedKeys.v31844, maskMove41), (EN.Certificate.SharedKeys.v33116, maskMove72), (EN.Certificate.SharedKeys.v33158, maskMove44), (EN.Certificate.SharedKeys.v33224, maskMove63), (EN.Certificate.SharedKeys.v33302, maskMove45), (EN.Certificate.SharedKeys.v33581, maskMove73), (EN.Certificate.SharedKeys.v33659, maskMove48), (EN.Certificate.SharedKeys.v33737, maskMove65), (EN.Certificate.SharedKeys.v33828, maskMove49)]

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
  replayPatternAt 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1781673) 33554432, #[(⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48825, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06385, maskMove17), (EN.Certificate.SharedKeys.v18466, maskMove74), (EN.Certificate.SharedKeys.v18734, maskMove102), (EN.Certificate.SharedKeys.v19544, maskMove52), (EN.Certificate.SharedKeys.v19756, maskMove23), (EN.Certificate.SharedKeys.v22744, maskMove67), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v23273, maskMove53), (EN.Certificate.SharedKeys.v23363, maskMove25), (EN.Certificate.SharedKeys.v26100, maskMove75), (EN.Certificate.SharedKeys.v26307, maskMove103), (EN.Certificate.SharedKeys.v27005, maskMove56), (EN.Certificate.SharedKeys.v27108, maskMove31), (EN.Certificate.SharedKeys.v30515, maskMove69), (EN.Certificate.SharedKeys.v30582, maskMove32), (EN.Certificate.SharedKeys.v31013, maskMove57), (EN.Certificate.SharedKeys.v31092, maskMove33), (EN.Certificate.SharedKeys.v28468, maskMove76), (EN.Certificate.SharedKeys.v28578, maskMove38), (EN.Certificate.SharedKeys.v29127, maskMove60), (EN.Certificate.SharedKeys.v29259, maskMove39), (EN.Certificate.SharedKeys.v31403, maskMove71), (EN.Certificate.SharedKeys.v31470, maskMove40), (EN.Certificate.SharedKeys.v31765, maskMove61), (EN.Certificate.SharedKeys.v31844, maskMove41), (EN.Certificate.SharedKeys.v33333, maskMove77), (EN.Certificate.SharedKeys.v33371, maskMove46), (EN.Certificate.SharedKeys.v33437, maskMove64), (EN.Certificate.SharedKeys.v33515, maskMove47), (EN.Certificate.SharedKeys.v33581, maskMove73), (EN.Certificate.SharedKeys.v33659, maskMove48), (EN.Certificate.SharedKeys.v33737, maskMove65), (EN.Certificate.SharedKeys.v33828, maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows07280
end
