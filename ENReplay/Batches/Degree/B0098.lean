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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723743
  destination := 45054
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723775
  destination := 45055
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-388643) 67108864, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05817, maskMove0), (EN.Certificate.SharedKeys.v24540, maskMove1), (EN.Certificate.SharedKeys.v24624, maskMove2), (EN.Certificate.SharedKeys.v24981, maskMove3), (EN.Certificate.SharedKeys.v25052, maskMove4), (EN.Certificate.SharedKeys.v24981, maskMove5), (EN.Certificate.SharedKeys.v25052, maskMove6), (EN.Certificate.SharedKeys.v27371, maskMove7), (EN.Certificate.SharedKeys.v27393, maskMove8), (EN.Certificate.SharedKeys.v27683, maskMove9), (EN.Certificate.SharedKeys.v27724, maskMove10), (EN.Certificate.SharedKeys.v28024, maskMove11), (EN.Certificate.SharedKeys.v28072, maskMove12), (EN.Certificate.SharedKeys.v28839, maskMove13), (EN.Certificate.SharedKeys.v28917, maskMove14), (EN.Certificate.SharedKeys.v29567, maskMove15), (EN.Certificate.SharedKeys.v29658, maskMove16), (EN.Certificate.SharedKeys.v27683, maskMove17), (EN.Certificate.SharedKeys.v27724, maskMove18), (EN.Certificate.SharedKeys.v28839, maskMove19), (EN.Certificate.SharedKeys.v28917, maskMove20), (EN.Certificate.SharedKeys.v28024, maskMove21), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v29567, maskMove23), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v29857, maskMove25), (EN.Certificate.SharedKeys.v29903, maskMove26), (EN.Certificate.SharedKeys.v30143, maskMove27), (EN.Certificate.SharedKeys.v30234, maskMove28), (EN.Certificate.SharedKeys.v30143, maskMove29), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30265, maskMove31), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1131327) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00583, maskMove33), (EN.Certificate.SharedKeys.v02045, maskMove34), (EN.Certificate.SharedKeys.v02797, maskMove35), (EN.Certificate.SharedKeys.v03026, maskMove36), (EN.Certificate.SharedKeys.v03342, maskMove37), (EN.Certificate.SharedKeys.v03108, maskMove38), (EN.Certificate.SharedKeys.v03529, maskMove39), (EN.Certificate.SharedKeys.v03607, maskMove40), (EN.Certificate.SharedKeys.v03706, maskMove41)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-471325) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00581, maskMove33), (EN.Certificate.SharedKeys.v02256, maskMove42), (EN.Certificate.SharedKeys.v02936, maskMove43), (EN.Certificate.SharedKeys.v03062, maskMove44), (EN.Certificate.SharedKeys.v03468, maskMove45), (EN.Certificate.SharedKeys.v03108, maskMove38), (EN.Certificate.SharedKeys.v03529, maskMove39), (EN.Certificate.SharedKeys.v03607, maskMove40), (EN.Certificate.SharedKeys.v03706, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1745951) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00599, maskMove33), (EN.Certificate.SharedKeys.v01528, maskMove46), (EN.Certificate.SharedKeys.v01780, maskMove47), (EN.Certificate.SharedKeys.v02797, maskMove35), (EN.Certificate.SharedKeys.v03342, maskMove37), (EN.Certificate.SharedKeys.v02936, maskMove43), (EN.Certificate.SharedKeys.v03468, maskMove45), (EN.Certificate.SharedKeys.v03529, maskMove39), (EN.Certificate.SharedKeys.v03706, maskMove41)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-882269) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00589, maskMove33), (EN.Certificate.SharedKeys.v01665, maskMove48), (EN.Certificate.SharedKeys.v01780, maskMove47), (EN.Certificate.SharedKeys.v03026, maskMove36), (EN.Certificate.SharedKeys.v03342, maskMove37), (EN.Certificate.SharedKeys.v03062, maskMove44), (EN.Certificate.SharedKeys.v03468, maskMove45), (EN.Certificate.SharedKeys.v03607, maskMove40), (EN.Certificate.SharedKeys.v03706, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-302011) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02244, maskMove49), (EN.Certificate.SharedKeys.v05827, maskMove50), (EN.Certificate.SharedKeys.v06771, maskMove51), (EN.Certificate.SharedKeys.v08807, maskMove52), (EN.Certificate.SharedKeys.v09301, maskMove53), (EN.Certificate.SharedKeys.v08891, maskMove54), (EN.Certificate.SharedKeys.v09349, maskMove55), (EN.Certificate.SharedKeys.v12104, maskMove56), (EN.Certificate.SharedKeys.v12225, maskMove57), (EN.Certificate.SharedKeys.v12752, maskMove58), (EN.Certificate.SharedKeys.v13008, maskMove59), (EN.Certificate.SharedKeys.v13602, maskMove60), (EN.Certificate.SharedKeys.v13805, maskMove61), (EN.Certificate.SharedKeys.v13620, maskMove62), (EN.Certificate.SharedKeys.v13823, maskMove63), (EN.Certificate.SharedKeys.v14040, maskMove64), (EN.Certificate.SharedKeys.v14316, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-418125) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02256, maskMove49), (EN.Certificate.SharedKeys.v04633, maskMove66), (EN.Certificate.SharedKeys.v06616, maskMove67), (EN.Certificate.SharedKeys.v06651, maskMove68), (EN.Certificate.SharedKeys.v09077, maskMove69), (EN.Certificate.SharedKeys.v06771, maskMove51), (EN.Certificate.SharedKeys.v09301, maskMove53), (EN.Certificate.SharedKeys.v09349, maskMove55), (EN.Certificate.SharedKeys.v12225, maskMove57), (EN.Certificate.SharedKeys.v12436, maskMove70), (EN.Certificate.SharedKeys.v12711, maskMove71), (EN.Certificate.SharedKeys.v12736, maskMove72), (EN.Certificate.SharedKeys.v13444, maskMove73), (EN.Certificate.SharedKeys.v13008, maskMove59), (EN.Certificate.SharedKeys.v13805, maskMove61), (EN.Certificate.SharedKeys.v13823, maskMove63), (EN.Certificate.SharedKeys.v14316, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-657593) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02251, maskMove49), (EN.Certificate.SharedKeys.v05307, maskMove74), (EN.Certificate.SharedKeys.v06616, maskMove67), (EN.Certificate.SharedKeys.v07530, maskMove75), (EN.Certificate.SharedKeys.v09077, maskMove69), (EN.Certificate.SharedKeys.v08807, maskMove52), (EN.Certificate.SharedKeys.v09301, maskMove53), (EN.Certificate.SharedKeys.v12104, maskMove56), (EN.Certificate.SharedKeys.v12225, maskMove57), (EN.Certificate.SharedKeys.v09947, maskMove76), (EN.Certificate.SharedKeys.v12711, maskMove71), (EN.Certificate.SharedKeys.v11048, maskMove77), (EN.Certificate.SharedKeys.v13444, maskMove73), (EN.Certificate.SharedKeys.v13602, maskMove60), (EN.Certificate.SharedKeys.v13805, maskMove61), (EN.Certificate.SharedKeys.v14040, maskMove64), (EN.Certificate.SharedKeys.v14316, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-218949) 8388608, #[(⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02247, maskMove49), (EN.Certificate.SharedKeys.v05405, maskMove78), (EN.Certificate.SharedKeys.v06651, maskMove68), (EN.Certificate.SharedKeys.v07530, maskMove75), (EN.Certificate.SharedKeys.v09077, maskMove69), (EN.Certificate.SharedKeys.v08891, maskMove54), (EN.Certificate.SharedKeys.v09349, maskMove55), (EN.Certificate.SharedKeys.v12104, maskMove56), (EN.Certificate.SharedKeys.v12225, maskMove57), (EN.Certificate.SharedKeys.v10010, maskMove79), (EN.Certificate.SharedKeys.v12736, maskMove72), (EN.Certificate.SharedKeys.v11048, maskMove77), (EN.Certificate.SharedKeys.v13444, maskMove73), (EN.Certificate.SharedKeys.v13620, maskMove62), (EN.Certificate.SharedKeys.v13823, maskMove63), (EN.Certificate.SharedKeys.v14040, maskMove64), (EN.Certificate.SharedKeys.v14316, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1185313) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02243, maskMove49), (EN.Certificate.SharedKeys.v08645, maskMove80), (EN.Certificate.SharedKeys.v12436, maskMove70), (EN.Certificate.SharedKeys.v09947, maskMove76), (EN.Certificate.SharedKeys.v12711, maskMove71), (EN.Certificate.SharedKeys.v10010, maskMove79), (EN.Certificate.SharedKeys.v12736, maskMove72), (EN.Certificate.SharedKeys.v11048, maskMove77), (EN.Certificate.SharedKeys.v13444, maskMove73), (EN.Certificate.SharedKeys.v12752, maskMove58), (EN.Certificate.SharedKeys.v13008, maskMove59), (EN.Certificate.SharedKeys.v13602, maskMove60), (EN.Certificate.SharedKeys.v13805, maskMove61), (EN.Certificate.SharedKeys.v13620, maskMove62), (EN.Certificate.SharedKeys.v13823, maskMove63), (EN.Certificate.SharedKeys.v14040, maskMove64), (EN.Certificate.SharedKeys.v14316, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (661795) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02045, maskMove49), (EN.Certificate.SharedKeys.v04562, maskMove66), (EN.Certificate.SharedKeys.v06406, maskMove67), (EN.Certificate.SharedKeys.v06462, maskMove68), (EN.Certificate.SharedKeys.v08910, maskMove69), (EN.Certificate.SharedKeys.v06660, maskMove51), (EN.Certificate.SharedKeys.v09181, maskMove53), (EN.Certificate.SharedKeys.v09221, maskMove55), (EN.Certificate.SharedKeys.v12139, maskMove57), (EN.Certificate.SharedKeys.v12374, maskMove70), (EN.Certificate.SharedKeys.v12647, maskMove71), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v13417, maskMove73), (EN.Certificate.SharedKeys.v12878, maskMove59), (EN.Certificate.SharedKeys.v13664, maskMove61), (EN.Certificate.SharedKeys.v13725, maskMove82), (EN.Certificate.SharedKeys.v14243, maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (219871) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02033, maskMove49), (EN.Certificate.SharedKeys.v05826, maskMove83), (EN.Certificate.SharedKeys.v06660, maskMove51), (EN.Certificate.SharedKeys.v08660, maskMove52), (EN.Certificate.SharedKeys.v09181, maskMove53), (EN.Certificate.SharedKeys.v08716, maskMove54), (EN.Certificate.SharedKeys.v09221, maskMove55), (EN.Certificate.SharedKeys.v12021, maskMove84), (EN.Certificate.SharedKeys.v12139, maskMove57), (EN.Certificate.SharedKeys.v12750, maskMove85), (EN.Certificate.SharedKeys.v12878, maskMove59), (EN.Certificate.SharedKeys.v13461, maskMove60), (EN.Certificate.SharedKeys.v13664, maskMove61), (EN.Certificate.SharedKeys.v13522, maskMove86), (EN.Certificate.SharedKeys.v13725, maskMove82), (EN.Certificate.SharedKeys.v13967, maskMove64), (EN.Certificate.SharedKeys.v14243, maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1195915) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02040, maskMove49), (EN.Certificate.SharedKeys.v05216, maskMove74), (EN.Certificate.SharedKeys.v06406, maskMove67), (EN.Certificate.SharedKeys.v07498, maskMove87), (EN.Certificate.SharedKeys.v08910, maskMove69), (EN.Certificate.SharedKeys.v08660, maskMove52), (EN.Certificate.SharedKeys.v09181, maskMove53), (EN.Certificate.SharedKeys.v12021, maskMove84), (EN.Certificate.SharedKeys.v12139, maskMove57), (EN.Certificate.SharedKeys.v09856, maskMove76), (EN.Certificate.SharedKeys.v12647, maskMove71), (EN.Certificate.SharedKeys.v10996, maskMove77), (EN.Certificate.SharedKeys.v13417, maskMove73), (EN.Certificate.SharedKeys.v13461, maskMove60), (EN.Certificate.SharedKeys.v13664, maskMove61), (EN.Certificate.SharedKeys.v13967, maskMove64), (EN.Certificate.SharedKeys.v14243, maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-204747) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02036, maskMove49), (EN.Certificate.SharedKeys.v05370, maskMove78), (EN.Certificate.SharedKeys.v06462, maskMove68), (EN.Certificate.SharedKeys.v07498, maskMove87), (EN.Certificate.SharedKeys.v08910, maskMove69), (EN.Certificate.SharedKeys.v08716, maskMove54), (EN.Certificate.SharedKeys.v09221, maskMove55), (EN.Certificate.SharedKeys.v12021, maskMove84), (EN.Certificate.SharedKeys.v12139, maskMove57), (EN.Certificate.SharedKeys.v09982, maskMove79), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v10996, maskMove77), (EN.Certificate.SharedKeys.v13417, maskMove73), (EN.Certificate.SharedKeys.v13522, maskMove86), (EN.Certificate.SharedKeys.v13725, maskMove82), (EN.Certificate.SharedKeys.v13967, maskMove64), (EN.Certificate.SharedKeys.v14243, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (5863) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02032, maskMove49), (EN.Certificate.SharedKeys.v08618, maskMove80), (EN.Certificate.SharedKeys.v12374, maskMove70), (EN.Certificate.SharedKeys.v09856, maskMove76), (EN.Certificate.SharedKeys.v12647, maskMove71), (EN.Certificate.SharedKeys.v09982, maskMove79), (EN.Certificate.SharedKeys.v12673, maskMove81), (EN.Certificate.SharedKeys.v10996, maskMove77), (EN.Certificate.SharedKeys.v13417, maskMove73), (EN.Certificate.SharedKeys.v12750, maskMove85), (EN.Certificate.SharedKeys.v12878, maskMove59), (EN.Certificate.SharedKeys.v13461, maskMove60), (EN.Certificate.SharedKeys.v13664, maskMove61), (EN.Certificate.SharedKeys.v13522, maskMove86), (EN.Certificate.SharedKeys.v13725, maskMove82), (EN.Certificate.SharedKeys.v13967, maskMove64), (EN.Certificate.SharedKeys.v14243, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-453225) 33554432, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05827, maskMove88), (EN.Certificate.SharedKeys.v16466, maskMove89), (EN.Certificate.SharedKeys.v17236, maskMove90), (EN.Certificate.SharedKeys.v18512, maskMove91), (EN.Certificate.SharedKeys.v19335, maskMove92), (EN.Certificate.SharedKeys.v18521, maskMove93), (EN.Certificate.SharedKeys.v19342, maskMove94), (EN.Certificate.SharedKeys.v22578, maskMove95), (EN.Certificate.SharedKeys.v23169, maskMove96), (EN.Certificate.SharedKeys.v22326, maskMove97), (EN.Certificate.SharedKeys.v24333, maskMove98), (EN.Certificate.SharedKeys.v26161, maskMove99), (EN.Certificate.SharedKeys.v26850, maskMove100), (EN.Certificate.SharedKeys.v26180, maskMove101), (EN.Certificate.SharedKeys.v26860, maskMove102), (EN.Certificate.SharedKeys.v30332, maskMove103), (EN.Certificate.SharedKeys.v30785, maskMove104), (EN.Certificate.SharedKeys.v24286, maskMove105), (EN.Certificate.SharedKeys.v24353, maskMove106), (EN.Certificate.SharedKeys.v26752, maskMove107), (EN.Certificate.SharedKeys.v26884, maskMove108), (EN.Certificate.SharedKeys.v26758, maskMove109), (EN.Certificate.SharedKeys.v26890, maskMove110), (EN.Certificate.SharedKeys.v30765, maskMove111), (EN.Certificate.SharedKeys.v30820, maskMove112), (EN.Certificate.SharedKeys.v31331, maskMove113), (EN.Certificate.SharedKeys.v31365, maskMove114), (EN.Certificate.SharedKeys.v31445, maskMove115), (EN.Certificate.SharedKeys.v31500, maskMove116), (EN.Certificate.SharedKeys.v31452, maskMove117), (EN.Certificate.SharedKeys.v31507, maskMove118), (EN.Certificate.SharedKeys.v31574, maskMove119), (EN.Certificate.SharedKeys.v31616, maskMove120)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133590
  destination := 6823
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1250565) 67108864, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05826, maskMove0), (EN.Certificate.SharedKeys.v16478, maskMove1), (EN.Certificate.SharedKeys.v17236, maskMove2), (EN.Certificate.SharedKeys.v18542, maskMove3), (EN.Certificate.SharedKeys.v19335, maskMove4), (EN.Certificate.SharedKeys.v18547, maskMove5), (EN.Certificate.SharedKeys.v19342, maskMove6), (EN.Certificate.SharedKeys.v22599, maskMove7), (EN.Certificate.SharedKeys.v23169, maskMove8), (EN.Certificate.SharedKeys.v24268, maskMove9), (EN.Certificate.SharedKeys.v24333, maskMove10), (EN.Certificate.SharedKeys.v26718, maskMove11), (EN.Certificate.SharedKeys.v26850, maskMove12), (EN.Certificate.SharedKeys.v26728, maskMove13), (EN.Certificate.SharedKeys.v26860, maskMove14), (EN.Certificate.SharedKeys.v30748, maskMove15), (EN.Certificate.SharedKeys.v30785, maskMove16), (EN.Certificate.SharedKeys.v22353, maskMove17), (EN.Certificate.SharedKeys.v24353, maskMove18), (EN.Certificate.SharedKeys.v26195, maskMove19), (EN.Certificate.SharedKeys.v26884, maskMove20), (EN.Certificate.SharedKeys.v26206, maskMove21), (EN.Certificate.SharedKeys.v26890, maskMove22), (EN.Certificate.SharedKeys.v30359, maskMove23), (EN.Certificate.SharedKeys.v30820, maskMove24), (EN.Certificate.SharedKeys.v31342, maskMove25), (EN.Certificate.SharedKeys.v31365, maskMove26), (EN.Certificate.SharedKeys.v31463, maskMove27), (EN.Certificate.SharedKeys.v31500, maskMove28), (EN.Certificate.SharedKeys.v31467, maskMove29), (EN.Certificate.SharedKeys.v31507, maskMove30), (EN.Certificate.SharedKeys.v31585, maskMove31), (EN.Certificate.SharedKeys.v31616, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1555099) 33554432, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05825, maskMove0), (EN.Certificate.SharedKeys.v17942, maskMove33), (EN.Certificate.SharedKeys.v18512, maskMove34), (EN.Certificate.SharedKeys.v18542, maskMove3), (EN.Certificate.SharedKeys.v19335, maskMove4), (EN.Certificate.SharedKeys.v22483, maskMove35), (EN.Certificate.SharedKeys.v22578, maskMove36), (EN.Certificate.SharedKeys.v22599, maskMove7), (EN.Certificate.SharedKeys.v23169, maskMove8), (EN.Certificate.SharedKeys.v25982, maskMove37), (EN.Certificate.SharedKeys.v26161, maskMove38), (EN.Certificate.SharedKeys.v26718, maskMove11), (EN.Certificate.SharedKeys.v26850, maskMove12), (EN.Certificate.SharedKeys.v30302, maskMove39), (EN.Certificate.SharedKeys.v30332, maskMove40), (EN.Certificate.SharedKeys.v30748, maskMove15), (EN.Certificate.SharedKeys.v30785, maskMove16), (EN.Certificate.SharedKeys.v26006, maskMove41), (EN.Certificate.SharedKeys.v26752, maskMove42), (EN.Certificate.SharedKeys.v26195, maskMove19), (EN.Certificate.SharedKeys.v26884, maskMove20), (EN.Certificate.SharedKeys.v30313, maskMove43), (EN.Certificate.SharedKeys.v30765, maskMove44), (EN.Certificate.SharedKeys.v30359, maskMove23), (EN.Certificate.SharedKeys.v30820, maskMove24), (EN.Certificate.SharedKeys.v31391, maskMove45), (EN.Certificate.SharedKeys.v31445, maskMove46), (EN.Certificate.SharedKeys.v31463, maskMove27), (EN.Certificate.SharedKeys.v31500, maskMove28), (EN.Certificate.SharedKeys.v31530, maskMove47), (EN.Certificate.SharedKeys.v31574, maskMove48), (EN.Certificate.SharedKeys.v31585, maskMove31), (EN.Certificate.SharedKeys.v31616, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (246687) 67108864, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05824, maskMove0), (EN.Certificate.SharedKeys.v17957, maskMove49), (EN.Certificate.SharedKeys.v18521, maskMove50), (EN.Certificate.SharedKeys.v18547, maskMove5), (EN.Certificate.SharedKeys.v19342, maskMove6), (EN.Certificate.SharedKeys.v22483, maskMove35), (EN.Certificate.SharedKeys.v22578, maskMove36), (EN.Certificate.SharedKeys.v22599, maskMove7), (EN.Certificate.SharedKeys.v23169, maskMove8), (EN.Certificate.SharedKeys.v25991, maskMove51), (EN.Certificate.SharedKeys.v26180, maskMove52), (EN.Certificate.SharedKeys.v26728, maskMove13), (EN.Certificate.SharedKeys.v26860, maskMove14), (EN.Certificate.SharedKeys.v30302, maskMove39), (EN.Certificate.SharedKeys.v30332, maskMove40), (EN.Certificate.SharedKeys.v30748, maskMove15), (EN.Certificate.SharedKeys.v30785, maskMove16), (EN.Certificate.SharedKeys.v26024, maskMove53), (EN.Certificate.SharedKeys.v26758, maskMove54), (EN.Certificate.SharedKeys.v26206, maskMove21), (EN.Certificate.SharedKeys.v26890, maskMove22), (EN.Certificate.SharedKeys.v30313, maskMove43), (EN.Certificate.SharedKeys.v30765, maskMove44), (EN.Certificate.SharedKeys.v30359, maskMove23), (EN.Certificate.SharedKeys.v30820, maskMove24), (EN.Certificate.SharedKeys.v31398, maskMove55), (EN.Certificate.SharedKeys.v31452, maskMove56), (EN.Certificate.SharedKeys.v31467, maskMove29), (EN.Certificate.SharedKeys.v31507, maskMove30), (EN.Certificate.SharedKeys.v31530, maskMove47), (EN.Certificate.SharedKeys.v31574, maskMove48), (EN.Certificate.SharedKeys.v31585, maskMove31), (EN.Certificate.SharedKeys.v31616, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-555059) 33554432, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05823, maskMove0), (EN.Certificate.SharedKeys.v21903, maskMove57), (EN.Certificate.SharedKeys.v22326, maskMove58), (EN.Certificate.SharedKeys.v24268, maskMove9), (EN.Certificate.SharedKeys.v24333, maskMove10), (EN.Certificate.SharedKeys.v25982, maskMove37), (EN.Certificate.SharedKeys.v26161, maskMove38), (EN.Certificate.SharedKeys.v26718, maskMove11), (EN.Certificate.SharedKeys.v26850, maskMove12), (EN.Certificate.SharedKeys.v25991, maskMove51), (EN.Certificate.SharedKeys.v26180, maskMove52), (EN.Certificate.SharedKeys.v26728, maskMove13), (EN.Certificate.SharedKeys.v26860, maskMove14), (EN.Certificate.SharedKeys.v30302, maskMove39), (EN.Certificate.SharedKeys.v30332, maskMove40), (EN.Certificate.SharedKeys.v30748, maskMove15), (EN.Certificate.SharedKeys.v30785, maskMove16), (EN.Certificate.SharedKeys.v31299, maskMove59), (EN.Certificate.SharedKeys.v31331, maskMove60), (EN.Certificate.SharedKeys.v31342, maskMove25), (EN.Certificate.SharedKeys.v31365, maskMove26), (EN.Certificate.SharedKeys.v31391, maskMove45), (EN.Certificate.SharedKeys.v31445, maskMove46), (EN.Certificate.SharedKeys.v31463, maskMove27), (EN.Certificate.SharedKeys.v31500, maskMove28), (EN.Certificate.SharedKeys.v31398, maskMove55), (EN.Certificate.SharedKeys.v31452, maskMove56), (EN.Certificate.SharedKeys.v31467, maskMove29), (EN.Certificate.SharedKeys.v31507, maskMove30), (EN.Certificate.SharedKeys.v31530, maskMove47), (EN.Certificate.SharedKeys.v31574, maskMove48), (EN.Certificate.SharedKeys.v31585, maskMove31), (EN.Certificate.SharedKeys.v31616, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-111851) 8388608, #[(⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05822, maskMove0), (EN.Certificate.SharedKeys.v21923, maskMove61), (EN.Certificate.SharedKeys.v24286, maskMove62), (EN.Certificate.SharedKeys.v22353, maskMove17), (EN.Certificate.SharedKeys.v24353, maskMove18), (EN.Certificate.SharedKeys.v26006, maskMove41), (EN.Certificate.SharedKeys.v26752, maskMove42), (EN.Certificate.SharedKeys.v26195, maskMove19), (EN.Certificate.SharedKeys.v26884, maskMove20), (EN.Certificate.SharedKeys.v26024, maskMove53), (EN.Certificate.SharedKeys.v26758, maskMove54), (EN.Certificate.SharedKeys.v26206, maskMove21), (EN.Certificate.SharedKeys.v26890, maskMove22), (EN.Certificate.SharedKeys.v30313, maskMove43), (EN.Certificate.SharedKeys.v30765, maskMove44), (EN.Certificate.SharedKeys.v30359, maskMove23), (EN.Certificate.SharedKeys.v30820, maskMove24), (EN.Certificate.SharedKeys.v31299, maskMove59), (EN.Certificate.SharedKeys.v31331, maskMove60), (EN.Certificate.SharedKeys.v31342, maskMove25), (EN.Certificate.SharedKeys.v31365, maskMove26), (EN.Certificate.SharedKeys.v31391, maskMove45), (EN.Certificate.SharedKeys.v31445, maskMove46), (EN.Certificate.SharedKeys.v31463, maskMove27), (EN.Certificate.SharedKeys.v31500, maskMove28), (EN.Certificate.SharedKeys.v31398, maskMove55), (EN.Certificate.SharedKeys.v31452, maskMove56), (EN.Certificate.SharedKeys.v31467, maskMove29), (EN.Certificate.SharedKeys.v31507, maskMove30), (EN.Certificate.SharedKeys.v31530, maskMove47), (EN.Certificate.SharedKeys.v31574, maskMove48), (EN.Certificate.SharedKeys.v31585, maskMove31), (EN.Certificate.SharedKeys.v31616, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1401303) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00642, maskMove63), (EN.Certificate.SharedKeys.v02062, maskMove64), (EN.Certificate.SharedKeys.v02873, maskMove65), (EN.Certificate.SharedKeys.v02873, maskMove66), (EN.Certificate.SharedKeys.v03400, maskMove67), (EN.Certificate.SharedKeys.v03124, maskMove68), (EN.Certificate.SharedKeys.v03574, maskMove69), (EN.Certificate.SharedKeys.v03574, maskMove70), (EN.Certificate.SharedKeys.v03734, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2171667) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 5, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00640, maskMove63), (EN.Certificate.SharedKeys.v02273, maskMove72), (EN.Certificate.SharedKeys.v03012, maskMove73), (EN.Certificate.SharedKeys.v03012, maskMove74), (EN.Certificate.SharedKeys.v03484, maskMove75), (EN.Certificate.SharedKeys.v03124, maskMove68), (EN.Certificate.SharedKeys.v03574, maskMove69), (EN.Certificate.SharedKeys.v03574, maskMove70), (EN.Certificate.SharedKeys.v03734, maskMove71)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-800441) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00648, maskMove76), (EN.Certificate.SharedKeys.v01586, maskMove77), (EN.Certificate.SharedKeys.v01812, maskMove78), (EN.Certificate.SharedKeys.v02873, maskMove65), (EN.Certificate.SharedKeys.v03400, maskMove67), (EN.Certificate.SharedKeys.v03012, maskMove73), (EN.Certificate.SharedKeys.v03484, maskMove75), (EN.Certificate.SharedKeys.v03574, maskMove69), (EN.Certificate.SharedKeys.v03734, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-800441) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2230899) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02265, maskMove79), (EN.Certificate.SharedKeys.v05833, maskMove80), (EN.Certificate.SharedKeys.v06777, maskMove81), (EN.Certificate.SharedKeys.v08828, maskMove82), (EN.Certificate.SharedKeys.v09315, maskMove83), (EN.Certificate.SharedKeys.v08828, maskMove84), (EN.Certificate.SharedKeys.v09315, maskMove85), (EN.Certificate.SharedKeys.v12117, maskMove86), (EN.Certificate.SharedKeys.v12231, maskMove87), (EN.Certificate.SharedKeys.v12758, maskMove88), (EN.Certificate.SharedKeys.v13014, maskMove89), (EN.Certificate.SharedKeys.v13614, maskMove90), (EN.Certificate.SharedKeys.v13817, maskMove91), (EN.Certificate.SharedKeys.v13614, maskMove92), (EN.Certificate.SharedKeys.v13817, maskMove93), (EN.Certificate.SharedKeys.v14047, maskMove94), (EN.Certificate.SharedKeys.v14323, maskMove95)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2613) 8388608, #[(⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02273, maskMove79), (EN.Certificate.SharedKeys.v04639, maskMove96), (EN.Certificate.SharedKeys.v06630, maskMove97), (EN.Certificate.SharedKeys.v06630, maskMove98), (EN.Certificate.SharedKeys.v09084, maskMove99), (EN.Certificate.SharedKeys.v06777, maskMove81), (EN.Certificate.SharedKeys.v09315, maskMove83), (EN.Certificate.SharedKeys.v09315, maskMove85), (EN.Certificate.SharedKeys.v12231, maskMove87), (EN.Certificate.SharedKeys.v12442, maskMove100), (EN.Certificate.SharedKeys.v12718, maskMove101), (EN.Certificate.SharedKeys.v12718, maskMove102), (EN.Certificate.SharedKeys.v13450, maskMove103), (EN.Certificate.SharedKeys.v13014, maskMove89), (EN.Certificate.SharedKeys.v13817, maskMove91), (EN.Certificate.SharedKeys.v13817, maskMove93), (EN.Certificate.SharedKeys.v14323, maskMove95)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-639097) 16777216, #[(⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02268, maskMove104), (EN.Certificate.SharedKeys.v05335, maskMove105), (EN.Certificate.SharedKeys.v06630, maskMove97), (EN.Certificate.SharedKeys.v07543, maskMove106), (EN.Certificate.SharedKeys.v09084, maskMove99), (EN.Certificate.SharedKeys.v08828, maskMove82), (EN.Certificate.SharedKeys.v09315, maskMove83), (EN.Certificate.SharedKeys.v12117, maskMove86), (EN.Certificate.SharedKeys.v12231, maskMove87), (EN.Certificate.SharedKeys.v09961, maskMove107), (EN.Certificate.SharedKeys.v12718, maskMove101), (EN.Certificate.SharedKeys.v11054, maskMove108), (EN.Certificate.SharedKeys.v13450, maskMove103), (EN.Certificate.SharedKeys.v13614, maskMove90), (EN.Certificate.SharedKeys.v13817, maskMove91), (EN.Certificate.SharedKeys.v14047, maskMove94), (EN.Certificate.SharedKeys.v14323, maskMove95)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-639097) 16777216, #[(⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7983301) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02264, maskMove79), (EN.Certificate.SharedKeys.v08652, maskMove109), (EN.Certificate.SharedKeys.v12442, maskMove100), (EN.Certificate.SharedKeys.v09961, maskMove107), (EN.Certificate.SharedKeys.v12718, maskMove101), (EN.Certificate.SharedKeys.v09961, maskMove110), (EN.Certificate.SharedKeys.v12718, maskMove102), (EN.Certificate.SharedKeys.v11054, maskMove108), (EN.Certificate.SharedKeys.v13450, maskMove103), (EN.Certificate.SharedKeys.v12758, maskMove88), (EN.Certificate.SharedKeys.v13014, maskMove89), (EN.Certificate.SharedKeys.v13614, maskMove90), (EN.Certificate.SharedKeys.v13817, maskMove91), (EN.Certificate.SharedKeys.v13614, maskMove92), (EN.Certificate.SharedKeys.v13817, maskMove93), (EN.Certificate.SharedKeys.v14047, maskMove94), (EN.Certificate.SharedKeys.v14323, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (948549) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02062, maskMove79), (EN.Certificate.SharedKeys.v04568, maskMove96), (EN.Certificate.SharedKeys.v06413, maskMove97), (EN.Certificate.SharedKeys.v06413, maskMove98), (EN.Certificate.SharedKeys.v08917, maskMove99), (EN.Certificate.SharedKeys.v06666, maskMove81), (EN.Certificate.SharedKeys.v09188, maskMove83), (EN.Certificate.SharedKeys.v09188, maskMove85), (EN.Certificate.SharedKeys.v12145, maskMove87), (EN.Certificate.SharedKeys.v12380, maskMove100), (EN.Certificate.SharedKeys.v12652, maskMove111), (EN.Certificate.SharedKeys.v12652, maskMove112), (EN.Certificate.SharedKeys.v13422, maskMove113), (EN.Certificate.SharedKeys.v12884, maskMove89), (EN.Certificate.SharedKeys.v13671, maskMove91), (EN.Certificate.SharedKeys.v13671, maskMove93), (EN.Certificate.SharedKeys.v14250, maskMove95)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1604513) 33554432, #[(⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02054, maskMove79), (EN.Certificate.SharedKeys.v05832, maskMove114), (EN.Certificate.SharedKeys.v06666, maskMove81), (EN.Certificate.SharedKeys.v08667, maskMove82), (EN.Certificate.SharedKeys.v09188, maskMove83), (EN.Certificate.SharedKeys.v08667, maskMove84), (EN.Certificate.SharedKeys.v09188, maskMove85), (EN.Certificate.SharedKeys.v12027, maskMove115), (EN.Certificate.SharedKeys.v12145, maskMove87), (EN.Certificate.SharedKeys.v12756, maskMove116), (EN.Certificate.SharedKeys.v12884, maskMove89), (EN.Certificate.SharedKeys.v13468, maskMove90), (EN.Certificate.SharedKeys.v13671, maskMove91), (EN.Certificate.SharedKeys.v13468, maskMove92), (EN.Certificate.SharedKeys.v13671, maskMove93), (EN.Certificate.SharedKeys.v13974, maskMove94), (EN.Certificate.SharedKeys.v14250, maskMove95)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (506707) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02057, maskMove0), (EN.Certificate.SharedKeys.v05244, maskMove1), (EN.Certificate.SharedKeys.v06413, maskMove2), (EN.Certificate.SharedKeys.v07511, maskMove3), (EN.Certificate.SharedKeys.v08917, maskMove4), (EN.Certificate.SharedKeys.v08667, maskMove5), (EN.Certificate.SharedKeys.v09188, maskMove6), (EN.Certificate.SharedKeys.v12027, maskMove7), (EN.Certificate.SharedKeys.v12145, maskMove8), (EN.Certificate.SharedKeys.v09877, maskMove9), (EN.Certificate.SharedKeys.v12652, maskMove10), (EN.Certificate.SharedKeys.v11016, maskMove11), (EN.Certificate.SharedKeys.v13422, maskMove12), (EN.Certificate.SharedKeys.v13468, maskMove13), (EN.Certificate.SharedKeys.v13671, maskMove14), (EN.Certificate.SharedKeys.v13974, maskMove15), (EN.Certificate.SharedKeys.v14250, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (506707) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-741543) 33554432, #[(⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02053, maskMove17), (EN.Certificate.SharedKeys.v08632, maskMove18), (EN.Certificate.SharedKeys.v12380, maskMove19), (EN.Certificate.SharedKeys.v09877, maskMove9), (EN.Certificate.SharedKeys.v12652, maskMove10), (EN.Certificate.SharedKeys.v09877, maskMove20), (EN.Certificate.SharedKeys.v12652, maskMove21), (EN.Certificate.SharedKeys.v11016, maskMove11), (EN.Certificate.SharedKeys.v13422, maskMove12), (EN.Certificate.SharedKeys.v12756, maskMove22), (EN.Certificate.SharedKeys.v12884, maskMove23), (EN.Certificate.SharedKeys.v13468, maskMove13), (EN.Certificate.SharedKeys.v13671, maskMove14), (EN.Certificate.SharedKeys.v13468, maskMove24), (EN.Certificate.SharedKeys.v13671, maskMove25), (EN.Certificate.SharedKeys.v13974, maskMove15), (EN.Certificate.SharedKeys.v14250, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1512417) 33554432, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05833, maskMove26), (EN.Certificate.SharedKeys.v16467, maskMove27), (EN.Certificate.SharedKeys.v17237, maskMove28), (EN.Certificate.SharedKeys.v18513, maskMove29), (EN.Certificate.SharedKeys.v19336, maskMove30), (EN.Certificate.SharedKeys.v18513, maskMove31), (EN.Certificate.SharedKeys.v19336, maskMove32), (EN.Certificate.SharedKeys.v22579, maskMove33), (EN.Certificate.SharedKeys.v23170, maskMove34), (EN.Certificate.SharedKeys.v22327, maskMove35), (EN.Certificate.SharedKeys.v24334, maskMove36), (EN.Certificate.SharedKeys.v26163, maskMove37), (EN.Certificate.SharedKeys.v26851, maskMove38), (EN.Certificate.SharedKeys.v26163, maskMove39), (EN.Certificate.SharedKeys.v26851, maskMove40), (EN.Certificate.SharedKeys.v30333, maskMove41), (EN.Certificate.SharedKeys.v30786, maskMove42), (EN.Certificate.SharedKeys.v24287, maskMove43), (EN.Certificate.SharedKeys.v24354, maskMove44), (EN.Certificate.SharedKeys.v26753, maskMove45), (EN.Certificate.SharedKeys.v26885, maskMove46), (EN.Certificate.SharedKeys.v26753, maskMove47), (EN.Certificate.SharedKeys.v26885, maskMove48), (EN.Certificate.SharedKeys.v30766, maskMove49), (EN.Certificate.SharedKeys.v30821, maskMove50), (EN.Certificate.SharedKeys.v31332, maskMove51), (EN.Certificate.SharedKeys.v31366, maskMove52), (EN.Certificate.SharedKeys.v31446, maskMove53), (EN.Certificate.SharedKeys.v31501, maskMove54), (EN.Certificate.SharedKeys.v31446, maskMove55), (EN.Certificate.SharedKeys.v31501, maskMove56), (EN.Certificate.SharedKeys.v31575, maskMove57), (EN.Certificate.SharedKeys.v31617, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1116281) 8388608, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05832, maskMove26), (EN.Certificate.SharedKeys.v16479, maskMove59), (EN.Certificate.SharedKeys.v17237, maskMove28), (EN.Certificate.SharedKeys.v18543, maskMove60), (EN.Certificate.SharedKeys.v19336, maskMove30), (EN.Certificate.SharedKeys.v18543, maskMove61), (EN.Certificate.SharedKeys.v19336, maskMove32), (EN.Certificate.SharedKeys.v22600, maskMove62), (EN.Certificate.SharedKeys.v23170, maskMove34), (EN.Certificate.SharedKeys.v24269, maskMove63), (EN.Certificate.SharedKeys.v24334, maskMove36), (EN.Certificate.SharedKeys.v26719, maskMove64), (EN.Certificate.SharedKeys.v26851, maskMove38), (EN.Certificate.SharedKeys.v26719, maskMove65), (EN.Certificate.SharedKeys.v26851, maskMove40), (EN.Certificate.SharedKeys.v30749, maskMove66), (EN.Certificate.SharedKeys.v30786, maskMove42), (EN.Certificate.SharedKeys.v22354, maskMove67), (EN.Certificate.SharedKeys.v24354, maskMove44), (EN.Certificate.SharedKeys.v26197, maskMove68), (EN.Certificate.SharedKeys.v26885, maskMove46), (EN.Certificate.SharedKeys.v26197, maskMove69), (EN.Certificate.SharedKeys.v26885, maskMove48), (EN.Certificate.SharedKeys.v30360, maskMove70), (EN.Certificate.SharedKeys.v30821, maskMove50), (EN.Certificate.SharedKeys.v31343, maskMove71), (EN.Certificate.SharedKeys.v31366, maskMove52), (EN.Certificate.SharedKeys.v31464, maskMove72), (EN.Certificate.SharedKeys.v31501, maskMove54), (EN.Certificate.SharedKeys.v31464, maskMove73), (EN.Certificate.SharedKeys.v31501, maskMove56), (EN.Certificate.SharedKeys.v31586, maskMove74), (EN.Certificate.SharedKeys.v31617, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (116981) 67108864, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05831, maskMove75), (EN.Certificate.SharedKeys.v17946, maskMove76), (EN.Certificate.SharedKeys.v18513, maskMove29), (EN.Certificate.SharedKeys.v18543, maskMove60), (EN.Certificate.SharedKeys.v19336, maskMove30), (EN.Certificate.SharedKeys.v22484, maskMove77), (EN.Certificate.SharedKeys.v22579, maskMove33), (EN.Certificate.SharedKeys.v22600, maskMove62), (EN.Certificate.SharedKeys.v23170, maskMove34), (EN.Certificate.SharedKeys.v25983, maskMove78), (EN.Certificate.SharedKeys.v26163, maskMove37), (EN.Certificate.SharedKeys.v26719, maskMove64), (EN.Certificate.SharedKeys.v26851, maskMove38), (EN.Certificate.SharedKeys.v30303, maskMove79), (EN.Certificate.SharedKeys.v30333, maskMove41), (EN.Certificate.SharedKeys.v30749, maskMove66), (EN.Certificate.SharedKeys.v30786, maskMove42), (EN.Certificate.SharedKeys.v26010, maskMove80), (EN.Certificate.SharedKeys.v26753, maskMove45), (EN.Certificate.SharedKeys.v26197, maskMove68), (EN.Certificate.SharedKeys.v26885, maskMove46), (EN.Certificate.SharedKeys.v30314, maskMove81), (EN.Certificate.SharedKeys.v30766, maskMove49), (EN.Certificate.SharedKeys.v30360, maskMove70), (EN.Certificate.SharedKeys.v30821, maskMove50), (EN.Certificate.SharedKeys.v31392, maskMove82), (EN.Certificate.SharedKeys.v31446, maskMove53), (EN.Certificate.SharedKeys.v31464, maskMove72), (EN.Certificate.SharedKeys.v31501, maskMove54), (EN.Certificate.SharedKeys.v31531, maskMove83), (EN.Certificate.SharedKeys.v31575, maskMove57), (EN.Certificate.SharedKeys.v31586, maskMove74), (EN.Certificate.SharedKeys.v31617, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (116981) 67108864, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1338661) 67108864, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05830, maskMove26), (EN.Certificate.SharedKeys.v21904, maskMove84), (EN.Certificate.SharedKeys.v22327, maskMove35), (EN.Certificate.SharedKeys.v24269, maskMove63), (EN.Certificate.SharedKeys.v24334, maskMove36), (EN.Certificate.SharedKeys.v25983, maskMove78), (EN.Certificate.SharedKeys.v26163, maskMove37), (EN.Certificate.SharedKeys.v26719, maskMove64), (EN.Certificate.SharedKeys.v26851, maskMove38), (EN.Certificate.SharedKeys.v25983, maskMove85), (EN.Certificate.SharedKeys.v26163, maskMove39), (EN.Certificate.SharedKeys.v26719, maskMove65), (EN.Certificate.SharedKeys.v26851, maskMove40), (EN.Certificate.SharedKeys.v30303, maskMove79), (EN.Certificate.SharedKeys.v30333, maskMove41), (EN.Certificate.SharedKeys.v30749, maskMove66), (EN.Certificate.SharedKeys.v30786, maskMove42), (EN.Certificate.SharedKeys.v31300, maskMove86), (EN.Certificate.SharedKeys.v31332, maskMove51), (EN.Certificate.SharedKeys.v31343, maskMove71), (EN.Certificate.SharedKeys.v31366, maskMove52), (EN.Certificate.SharedKeys.v31392, maskMove82), (EN.Certificate.SharedKeys.v31446, maskMove53), (EN.Certificate.SharedKeys.v31464, maskMove72), (EN.Certificate.SharedKeys.v31501, maskMove54), (EN.Certificate.SharedKeys.v31392, maskMove87), (EN.Certificate.SharedKeys.v31446, maskMove55), (EN.Certificate.SharedKeys.v31464, maskMove73), (EN.Certificate.SharedKeys.v31501, maskMove56), (EN.Certificate.SharedKeys.v31531, maskMove83), (EN.Certificate.SharedKeys.v31575, maskMove57), (EN.Certificate.SharedKeys.v31586, maskMove74), (EN.Certificate.SharedKeys.v31617, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (138765) 67108864, #[(⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05829, maskMove26), (EN.Certificate.SharedKeys.v21924, maskMove88), (EN.Certificate.SharedKeys.v24287, maskMove43), (EN.Certificate.SharedKeys.v22354, maskMove67), (EN.Certificate.SharedKeys.v24354, maskMove44), (EN.Certificate.SharedKeys.v26010, maskMove80), (EN.Certificate.SharedKeys.v26753, maskMove45), (EN.Certificate.SharedKeys.v26197, maskMove68), (EN.Certificate.SharedKeys.v26885, maskMove46), (EN.Certificate.SharedKeys.v26010, maskMove89), (EN.Certificate.SharedKeys.v26753, maskMove47), (EN.Certificate.SharedKeys.v26197, maskMove69), (EN.Certificate.SharedKeys.v26885, maskMove48), (EN.Certificate.SharedKeys.v30314, maskMove81), (EN.Certificate.SharedKeys.v30766, maskMove49), (EN.Certificate.SharedKeys.v30360, maskMove70), (EN.Certificate.SharedKeys.v30821, maskMove50), (EN.Certificate.SharedKeys.v31300, maskMove86), (EN.Certificate.SharedKeys.v31332, maskMove51), (EN.Certificate.SharedKeys.v31343, maskMove71), (EN.Certificate.SharedKeys.v31366, maskMove52), (EN.Certificate.SharedKeys.v31392, maskMove82), (EN.Certificate.SharedKeys.v31446, maskMove53), (EN.Certificate.SharedKeys.v31464, maskMove72), (EN.Certificate.SharedKeys.v31501, maskMove54), (EN.Certificate.SharedKeys.v31392, maskMove87), (EN.Certificate.SharedKeys.v31446, maskMove55), (EN.Certificate.SharedKeys.v31464, maskMove73), (EN.Certificate.SharedKeys.v31501, maskMove56), (EN.Certificate.SharedKeys.v31531, maskMove83), (EN.Certificate.SharedKeys.v31575, maskMove57), (EN.Certificate.SharedKeys.v31586, maskMove74), (EN.Certificate.SharedKeys.v31617, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-883207) 33554432, #[(⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02082, maskMove17), (EN.Certificate.SharedKeys.v04574, maskMove90), (EN.Certificate.SharedKeys.v06427, maskMove2), (EN.Certificate.SharedKeys.v06476, maskMove91), (EN.Certificate.SharedKeys.v08930, maskMove4), (EN.Certificate.SharedKeys.v06680, maskMove92), (EN.Certificate.SharedKeys.v09194, maskMove6), (EN.Certificate.SharedKeys.v09234, maskMove93), (EN.Certificate.SharedKeys.v12151, maskMove8), (EN.Certificate.SharedKeys.v12343, maskMove19), (EN.Certificate.SharedKeys.v12659, maskMove10), (EN.Certificate.SharedKeys.v12680, maskMove21), (EN.Certificate.SharedKeys.v13428, maskMove12), (EN.Certificate.SharedKeys.v12891, maskMove23), (EN.Certificate.SharedKeys.v13678, maskMove14), (EN.Certificate.SharedKeys.v13732, maskMove25), (EN.Certificate.SharedKeys.v14256, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1455779) 33554432, #[(⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02070, maskMove17), (EN.Certificate.SharedKeys.v05839, maskMove94), (EN.Certificate.SharedKeys.v06680, maskMove92), (EN.Certificate.SharedKeys.v08674, maskMove5), (EN.Certificate.SharedKeys.v09194, maskMove6), (EN.Certificate.SharedKeys.v08723, maskMove95), (EN.Certificate.SharedKeys.v09234, maskMove93), (EN.Certificate.SharedKeys.v12032, maskMove7), (EN.Certificate.SharedKeys.v12151, maskMove8), (EN.Certificate.SharedKeys.v12763, maskMove22), (EN.Certificate.SharedKeys.v12891, maskMove23), (EN.Certificate.SharedKeys.v13475, maskMove13), (EN.Certificate.SharedKeys.v13678, maskMove14), (EN.Certificate.SharedKeys.v13529, maskMove24), (EN.Certificate.SharedKeys.v13732, maskMove25), (EN.Certificate.SharedKeys.v13980, maskMove15), (EN.Certificate.SharedKeys.v14256, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2835505) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02077, maskMove17), (EN.Certificate.SharedKeys.v05251, maskMove1), (EN.Certificate.SharedKeys.v06427, maskMove2), (EN.Certificate.SharedKeys.v07523, maskMove3), (EN.Certificate.SharedKeys.v08930, maskMove4), (EN.Certificate.SharedKeys.v08674, maskMove5), (EN.Certificate.SharedKeys.v09194, maskMove6), (EN.Certificate.SharedKeys.v12032, maskMove7), (EN.Certificate.SharedKeys.v12151, maskMove8), (EN.Certificate.SharedKeys.v09891, maskMove9), (EN.Certificate.SharedKeys.v12659, maskMove10), (EN.Certificate.SharedKeys.v11034, maskMove11), (EN.Certificate.SharedKeys.v13428, maskMove12), (EN.Certificate.SharedKeys.v13475, maskMove13), (EN.Certificate.SharedKeys.v13678, maskMove14), (EN.Certificate.SharedKeys.v13980, maskMove15), (EN.Certificate.SharedKeys.v14256, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-121927) 4194304, #[(⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02073, maskMove17), (EN.Certificate.SharedKeys.v05377, maskMove96), (EN.Certificate.SharedKeys.v06476, maskMove91), (EN.Certificate.SharedKeys.v07523, maskMove3), (EN.Certificate.SharedKeys.v08930, maskMove4), (EN.Certificate.SharedKeys.v08723, maskMove95), (EN.Certificate.SharedKeys.v09234, maskMove93), (EN.Certificate.SharedKeys.v12032, maskMove7), (EN.Certificate.SharedKeys.v12151, maskMove8), (EN.Certificate.SharedKeys.v09996, maskMove20), (EN.Certificate.SharedKeys.v12680, maskMove21), (EN.Certificate.SharedKeys.v11034, maskMove11), (EN.Certificate.SharedKeys.v13428, maskMove12), (EN.Certificate.SharedKeys.v13529, maskMove24), (EN.Certificate.SharedKeys.v13732, maskMove25), (EN.Certificate.SharedKeys.v13980, maskMove15), (EN.Certificate.SharedKeys.v14256, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1197251) 33554432, #[(⟨5, 187, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02069, maskMove17), (EN.Certificate.SharedKeys.v08558, maskMove18), (EN.Certificate.SharedKeys.v12343, maskMove19), (EN.Certificate.SharedKeys.v09891, maskMove9), (EN.Certificate.SharedKeys.v12659, maskMove10), (EN.Certificate.SharedKeys.v09996, maskMove20), (EN.Certificate.SharedKeys.v12680, maskMove21), (EN.Certificate.SharedKeys.v11034, maskMove11), (EN.Certificate.SharedKeys.v13428, maskMove12), (EN.Certificate.SharedKeys.v12763, maskMove22), (EN.Certificate.SharedKeys.v12891, maskMove23), (EN.Certificate.SharedKeys.v13475, maskMove13), (EN.Certificate.SharedKeys.v13678, maskMove14), (EN.Certificate.SharedKeys.v13529, maskMove24), (EN.Certificate.SharedKeys.v13732, maskMove25), (EN.Certificate.SharedKeys.v13980, maskMove15), (EN.Certificate.SharedKeys.v14256, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2318609) 67108864, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05840, maskMove26), (EN.Certificate.SharedKeys.v16468, maskMove27), (EN.Certificate.SharedKeys.v17239, maskMove28), (EN.Certificate.SharedKeys.v18515, maskMove29), (EN.Certificate.SharedKeys.v19337, maskMove30), (EN.Certificate.SharedKeys.v18523, maskMove31), (EN.Certificate.SharedKeys.v19344, maskMove32), (EN.Certificate.SharedKeys.v22581, maskMove33), (EN.Certificate.SharedKeys.v23171, maskMove34), (EN.Certificate.SharedKeys.v22329, maskMove35), (EN.Certificate.SharedKeys.v24335, maskMove36), (EN.Certificate.SharedKeys.v26164, maskMove37), (EN.Certificate.SharedKeys.v26852, maskMove38), (EN.Certificate.SharedKeys.v26181, maskMove39), (EN.Certificate.SharedKeys.v26861, maskMove40), (EN.Certificate.SharedKeys.v30334, maskMove41), (EN.Certificate.SharedKeys.v30787, maskMove42), (EN.Certificate.SharedKeys.v24282, maskMove43), (EN.Certificate.SharedKeys.v24355, maskMove44), (EN.Certificate.SharedKeys.v26754, maskMove45), (EN.Certificate.SharedKeys.v26886, maskMove46), (EN.Certificate.SharedKeys.v26759, maskMove47), (EN.Certificate.SharedKeys.v26891, maskMove48), (EN.Certificate.SharedKeys.v30767, maskMove49), (EN.Certificate.SharedKeys.v30822, maskMove50), (EN.Certificate.SharedKeys.v31333, maskMove51), (EN.Certificate.SharedKeys.v31367, maskMove52), (EN.Certificate.SharedKeys.v31447, maskMove53), (EN.Certificate.SharedKeys.v31502, maskMove54), (EN.Certificate.SharedKeys.v31453, maskMove55), (EN.Certificate.SharedKeys.v31508, maskMove56), (EN.Certificate.SharedKeys.v31576, maskMove57), (EN.Certificate.SharedKeys.v31618, maskMove58)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-366219) 33554432, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05839, maskMove26), (EN.Certificate.SharedKeys.v16480, maskMove59), (EN.Certificate.SharedKeys.v17239, maskMove28), (EN.Certificate.SharedKeys.v18544, maskMove60), (EN.Certificate.SharedKeys.v19337, maskMove30), (EN.Certificate.SharedKeys.v18548, maskMove61), (EN.Certificate.SharedKeys.v19344, maskMove32), (EN.Certificate.SharedKeys.v22601, maskMove62), (EN.Certificate.SharedKeys.v23171, maskMove34), (EN.Certificate.SharedKeys.v24270, maskMove63), (EN.Certificate.SharedKeys.v24335, maskMove36), (EN.Certificate.SharedKeys.v26720, maskMove64), (EN.Certificate.SharedKeys.v26852, maskMove38), (EN.Certificate.SharedKeys.v26729, maskMove65), (EN.Certificate.SharedKeys.v26861, maskMove40), (EN.Certificate.SharedKeys.v30750, maskMove66), (EN.Certificate.SharedKeys.v30787, maskMove42), (EN.Certificate.SharedKeys.v22348, maskMove67), (EN.Certificate.SharedKeys.v24355, maskMove44), (EN.Certificate.SharedKeys.v26196, maskMove68), (EN.Certificate.SharedKeys.v26886, maskMove46), (EN.Certificate.SharedKeys.v26202, maskMove69), (EN.Certificate.SharedKeys.v26891, maskMove48), (EN.Certificate.SharedKeys.v30361, maskMove70), (EN.Certificate.SharedKeys.v30822, maskMove50), (EN.Certificate.SharedKeys.v31344, maskMove71), (EN.Certificate.SharedKeys.v31367, maskMove52), (EN.Certificate.SharedKeys.v31465, maskMove72), (EN.Certificate.SharedKeys.v31502, maskMove54), (EN.Certificate.SharedKeys.v31468, maskMove73), (EN.Certificate.SharedKeys.v31508, maskMove56), (EN.Certificate.SharedKeys.v31587, maskMove74), (EN.Certificate.SharedKeys.v31618, maskMove58)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 133590
  destination := 6823
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-186317) 67108864, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05838, maskMove0), (EN.Certificate.SharedKeys.v17947, maskMove1), (EN.Certificate.SharedKeys.v18515, maskMove2), (EN.Certificate.SharedKeys.v18544, maskMove3), (EN.Certificate.SharedKeys.v19337, maskMove4), (EN.Certificate.SharedKeys.v22485, maskMove5), (EN.Certificate.SharedKeys.v22581, maskMove6), (EN.Certificate.SharedKeys.v22601, maskMove7), (EN.Certificate.SharedKeys.v23171, maskMove8), (EN.Certificate.SharedKeys.v25984, maskMove9), (EN.Certificate.SharedKeys.v26164, maskMove10), (EN.Certificate.SharedKeys.v26720, maskMove11), (EN.Certificate.SharedKeys.v26852, maskMove12), (EN.Certificate.SharedKeys.v30304, maskMove13), (EN.Certificate.SharedKeys.v30334, maskMove14), (EN.Certificate.SharedKeys.v30750, maskMove15), (EN.Certificate.SharedKeys.v30787, maskMove16), (EN.Certificate.SharedKeys.v26009, maskMove17), (EN.Certificate.SharedKeys.v26754, maskMove18), (EN.Certificate.SharedKeys.v26196, maskMove19), (EN.Certificate.SharedKeys.v26886, maskMove20), (EN.Certificate.SharedKeys.v30315, maskMove21), (EN.Certificate.SharedKeys.v30767, maskMove22), (EN.Certificate.SharedKeys.v30361, maskMove23), (EN.Certificate.SharedKeys.v30822, maskMove24), (EN.Certificate.SharedKeys.v31393, maskMove25), (EN.Certificate.SharedKeys.v31447, maskMove26), (EN.Certificate.SharedKeys.v31465, maskMove27), (EN.Certificate.SharedKeys.v31502, maskMove28), (EN.Certificate.SharedKeys.v31532, maskMove29), (EN.Certificate.SharedKeys.v31576, maskMove30), (EN.Certificate.SharedKeys.v31587, maskMove31), (EN.Certificate.SharedKeys.v31618, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2086217) 67108864, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05837, maskMove0), (EN.Certificate.SharedKeys.v17958, maskMove33), (EN.Certificate.SharedKeys.v18523, maskMove34), (EN.Certificate.SharedKeys.v18548, maskMove35), (EN.Certificate.SharedKeys.v19344, maskMove36), (EN.Certificate.SharedKeys.v22485, maskMove5), (EN.Certificate.SharedKeys.v22581, maskMove6), (EN.Certificate.SharedKeys.v22601, maskMove7), (EN.Certificate.SharedKeys.v23171, maskMove8), (EN.Certificate.SharedKeys.v25992, maskMove37), (EN.Certificate.SharedKeys.v26181, maskMove38), (EN.Certificate.SharedKeys.v26729, maskMove39), (EN.Certificate.SharedKeys.v26861, maskMove40), (EN.Certificate.SharedKeys.v30304, maskMove13), (EN.Certificate.SharedKeys.v30334, maskMove14), (EN.Certificate.SharedKeys.v30750, maskMove15), (EN.Certificate.SharedKeys.v30787, maskMove16), (EN.Certificate.SharedKeys.v26022, maskMove41), (EN.Certificate.SharedKeys.v26759, maskMove42), (EN.Certificate.SharedKeys.v26202, maskMove43), (EN.Certificate.SharedKeys.v26891, maskMove44), (EN.Certificate.SharedKeys.v30315, maskMove21), (EN.Certificate.SharedKeys.v30767, maskMove22), (EN.Certificate.SharedKeys.v30361, maskMove23), (EN.Certificate.SharedKeys.v30822, maskMove24), (EN.Certificate.SharedKeys.v31399, maskMove45), (EN.Certificate.SharedKeys.v31453, maskMove46), (EN.Certificate.SharedKeys.v31468, maskMove47), (EN.Certificate.SharedKeys.v31508, maskMove48), (EN.Certificate.SharedKeys.v31532, maskMove29), (EN.Certificate.SharedKeys.v31576, maskMove30), (EN.Certificate.SharedKeys.v31587, maskMove31), (EN.Certificate.SharedKeys.v31618, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-37501) 16777216, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05836, maskMove0), (EN.Certificate.SharedKeys.v21905, maskMove49), (EN.Certificate.SharedKeys.v22329, maskMove50), (EN.Certificate.SharedKeys.v24270, maskMove51), (EN.Certificate.SharedKeys.v24335, maskMove52), (EN.Certificate.SharedKeys.v25984, maskMove9), (EN.Certificate.SharedKeys.v26164, maskMove10), (EN.Certificate.SharedKeys.v26720, maskMove11), (EN.Certificate.SharedKeys.v26852, maskMove12), (EN.Certificate.SharedKeys.v25992, maskMove37), (EN.Certificate.SharedKeys.v26181, maskMove38), (EN.Certificate.SharedKeys.v26729, maskMove39), (EN.Certificate.SharedKeys.v26861, maskMove40), (EN.Certificate.SharedKeys.v30304, maskMove13), (EN.Certificate.SharedKeys.v30334, maskMove14), (EN.Certificate.SharedKeys.v30750, maskMove15), (EN.Certificate.SharedKeys.v30787, maskMove16), (EN.Certificate.SharedKeys.v31301, maskMove53), (EN.Certificate.SharedKeys.v31333, maskMove54), (EN.Certificate.SharedKeys.v31344, maskMove55), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31393, maskMove25), (EN.Certificate.SharedKeys.v31447, maskMove26), (EN.Certificate.SharedKeys.v31465, maskMove27), (EN.Certificate.SharedKeys.v31502, maskMove28), (EN.Certificate.SharedKeys.v31399, maskMove45), (EN.Certificate.SharedKeys.v31453, maskMove46), (EN.Certificate.SharedKeys.v31468, maskMove47), (EN.Certificate.SharedKeys.v31508, maskMove48), (EN.Certificate.SharedKeys.v31532, maskMove29), (EN.Certificate.SharedKeys.v31576, maskMove30), (EN.Certificate.SharedKeys.v31587, maskMove31), (EN.Certificate.SharedKeys.v31618, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-525197) 8388608, #[(⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05835, maskMove0), (EN.Certificate.SharedKeys.v21918, maskMove57), (EN.Certificate.SharedKeys.v24282, maskMove58), (EN.Certificate.SharedKeys.v22348, maskMove59), (EN.Certificate.SharedKeys.v24355, maskMove60), (EN.Certificate.SharedKeys.v26009, maskMove17), (EN.Certificate.SharedKeys.v26754, maskMove18), (EN.Certificate.SharedKeys.v26196, maskMove19), (EN.Certificate.SharedKeys.v26886, maskMove20), (EN.Certificate.SharedKeys.v26022, maskMove41), (EN.Certificate.SharedKeys.v26759, maskMove42), (EN.Certificate.SharedKeys.v26202, maskMove43), (EN.Certificate.SharedKeys.v26891, maskMove44), (EN.Certificate.SharedKeys.v30315, maskMove21), (EN.Certificate.SharedKeys.v30767, maskMove22), (EN.Certificate.SharedKeys.v30361, maskMove23), (EN.Certificate.SharedKeys.v30822, maskMove24), (EN.Certificate.SharedKeys.v31301, maskMove53), (EN.Certificate.SharedKeys.v31333, maskMove54), (EN.Certificate.SharedKeys.v31344, maskMove55), (EN.Certificate.SharedKeys.v31367, maskMove56), (EN.Certificate.SharedKeys.v31393, maskMove25), (EN.Certificate.SharedKeys.v31447, maskMove26), (EN.Certificate.SharedKeys.v31465, maskMove27), (EN.Certificate.SharedKeys.v31502, maskMove28), (EN.Certificate.SharedKeys.v31399, maskMove45), (EN.Certificate.SharedKeys.v31453, maskMove46), (EN.Certificate.SharedKeys.v31468, maskMove47), (EN.Certificate.SharedKeys.v31508, maskMove48), (EN.Certificate.SharedKeys.v31532, maskMove29), (EN.Certificate.SharedKeys.v31576, maskMove30), (EN.Certificate.SharedKeys.v31587, maskMove31), (EN.Certificate.SharedKeys.v31618, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-274115) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00615, maskMove61), (EN.Certificate.SharedKeys.v02124, maskMove62), (EN.Certificate.SharedKeys.v02831, maskMove63), (EN.Certificate.SharedKeys.v03041, maskMove64), (EN.Certificate.SharedKeys.v03379, maskMove65), (EN.Certificate.SharedKeys.v03162, maskMove66), (EN.Certificate.SharedKeys.v03543, maskMove67), (EN.Certificate.SharedKeys.v03619, maskMove68), (EN.Certificate.SharedKeys.v03721, maskMove69)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-274115) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-920633) 8388608, #[(⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00626, maskMove70), (EN.Certificate.SharedKeys.v01547, maskMove71), (EN.Certificate.SharedKeys.v01797, maskMove72), (EN.Certificate.SharedKeys.v02831, maskMove63), (EN.Certificate.SharedKeys.v03379, maskMove65), (EN.Certificate.SharedKeys.v02831, maskMove73), (EN.Certificate.SharedKeys.v03379, maskMove74), (EN.Certificate.SharedKeys.v03543, maskMove67), (EN.Certificate.SharedKeys.v03721, maskMove69)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2098097) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 5, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 511, 2, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00619, maskMove70), (EN.Certificate.SharedKeys.v01684, maskMove75), (EN.Certificate.SharedKeys.v01797, maskMove72), (EN.Certificate.SharedKeys.v03041, maskMove64), (EN.Certificate.SharedKeys.v03379, maskMove65), (EN.Certificate.SharedKeys.v03041, maskMove76), (EN.Certificate.SharedKeys.v03379, maskMove74), (EN.Certificate.SharedKeys.v03619, maskMove68), (EN.Certificate.SharedKeys.v03721, maskMove69)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-374721) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02112, maskMove77), (EN.Certificate.SharedKeys.v05845, maskMove78), (EN.Certificate.SharedKeys.v06687, maskMove79), (EN.Certificate.SharedKeys.v08681, maskMove80), (EN.Certificate.SharedKeys.v09200, maskMove81), (EN.Certificate.SharedKeys.v08751, maskMove82), (EN.Certificate.SharedKeys.v09262, maskMove83), (EN.Certificate.SharedKeys.v12045, maskMove84), (EN.Certificate.SharedKeys.v12164, maskMove85), (EN.Certificate.SharedKeys.v12784, maskMove86), (EN.Certificate.SharedKeys.v12912, maskMove87), (EN.Certificate.SharedKeys.v13501, maskMove88), (EN.Certificate.SharedKeys.v13704, maskMove89), (EN.Certificate.SharedKeys.v13562, maskMove90), (EN.Certificate.SharedKeys.v13765, maskMove91), (EN.Certificate.SharedKeys.v13994, maskMove92), (EN.Certificate.SharedKeys.v14270, maskMove93)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1238069) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02124, maskMove77), (EN.Certificate.SharedKeys.v04586, maskMove94), (EN.Certificate.SharedKeys.v06441, maskMove95), (EN.Certificate.SharedKeys.v06504, maskMove96), (EN.Certificate.SharedKeys.v08951, maskMove97), (EN.Certificate.SharedKeys.v06687, maskMove79), (EN.Certificate.SharedKeys.v09200, maskMove81), (EN.Certificate.SharedKeys.v09262, maskMove83), (EN.Certificate.SharedKeys.v12164, maskMove85), (EN.Certificate.SharedKeys.v12397, maskMove98), (EN.Certificate.SharedKeys.v12658, maskMove99), (EN.Certificate.SharedKeys.v12705, maskMove100), (EN.Certificate.SharedKeys.v13427, maskMove101), (EN.Certificate.SharedKeys.v12912, maskMove87), (EN.Certificate.SharedKeys.v13704, maskMove89), (EN.Certificate.SharedKeys.v13765, maskMove91), (EN.Certificate.SharedKeys.v14270, maskMove93)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1292563) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02119, maskMove77), (EN.Certificate.SharedKeys.v05230, maskMove102), (EN.Certificate.SharedKeys.v06441, maskMove95), (EN.Certificate.SharedKeys.v07505, maskMove103), (EN.Certificate.SharedKeys.v08951, maskMove97), (EN.Certificate.SharedKeys.v08681, maskMove80), (EN.Certificate.SharedKeys.v09200, maskMove81), (EN.Certificate.SharedKeys.v12045, maskMove84), (EN.Certificate.SharedKeys.v12164, maskMove85), (EN.Certificate.SharedKeys.v09870, maskMove104), (EN.Certificate.SharedKeys.v12658, maskMove99), (EN.Certificate.SharedKeys.v11009, maskMove105), (EN.Certificate.SharedKeys.v13427, maskMove101), (EN.Certificate.SharedKeys.v13501, maskMove88), (EN.Certificate.SharedKeys.v13704, maskMove89), (EN.Certificate.SharedKeys.v13994, maskMove92), (EN.Certificate.SharedKeys.v14270, maskMove93)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-129187) 33554432, #[(⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02115, maskMove77), (EN.Certificate.SharedKeys.v05384, maskMove106), (EN.Certificate.SharedKeys.v06504, maskMove96), (EN.Certificate.SharedKeys.v07505, maskMove103), (EN.Certificate.SharedKeys.v08951, maskMove97), (EN.Certificate.SharedKeys.v08751, maskMove82), (EN.Certificate.SharedKeys.v09262, maskMove83), (EN.Certificate.SharedKeys.v12045, maskMove84), (EN.Certificate.SharedKeys.v12164, maskMove85), (EN.Certificate.SharedKeys.v09989, maskMove107), (EN.Certificate.SharedKeys.v12705, maskMove100), (EN.Certificate.SharedKeys.v11009, maskMove105), (EN.Certificate.SharedKeys.v13427, maskMove101), (EN.Certificate.SharedKeys.v13562, maskMove90), (EN.Certificate.SharedKeys.v13765, maskMove91), (EN.Certificate.SharedKeys.v13994, maskMove92), (EN.Certificate.SharedKeys.v14270, maskMove93)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-194791) 33554432, #[(⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02111, maskMove77), (EN.Certificate.SharedKeys.v08625, maskMove108), (EN.Certificate.SharedKeys.v12397, maskMove98), (EN.Certificate.SharedKeys.v09870, maskMove104), (EN.Certificate.SharedKeys.v12658, maskMove99), (EN.Certificate.SharedKeys.v09989, maskMove107), (EN.Certificate.SharedKeys.v12705, maskMove100), (EN.Certificate.SharedKeys.v11009, maskMove105), (EN.Certificate.SharedKeys.v13427, maskMove101), (EN.Certificate.SharedKeys.v12784, maskMove86), (EN.Certificate.SharedKeys.v12912, maskMove87), (EN.Certificate.SharedKeys.v13501, maskMove88), (EN.Certificate.SharedKeys.v13704, maskMove89), (EN.Certificate.SharedKeys.v13562, maskMove90), (EN.Certificate.SharedKeys.v13765, maskMove91), (EN.Certificate.SharedKeys.v13994, maskMove92), (EN.Certificate.SharedKeys.v14270, maskMove93)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-434193) 8388608, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05845, maskMove109), (EN.Certificate.SharedKeys.v16469, maskMove110), (EN.Certificate.SharedKeys.v17240, maskMove111), (EN.Certificate.SharedKeys.v18516, maskMove2), (EN.Certificate.SharedKeys.v19338, maskMove4), (EN.Certificate.SharedKeys.v18525, maskMove34), (EN.Certificate.SharedKeys.v19345, maskMove36), (EN.Certificate.SharedKeys.v22582, maskMove6), (EN.Certificate.SharedKeys.v23172, maskMove8), (EN.Certificate.SharedKeys.v22332, maskMove50), (EN.Certificate.SharedKeys.v24337, maskMove52), (EN.Certificate.SharedKeys.v26165, maskMove10), (EN.Certificate.SharedKeys.v26854, maskMove12), (EN.Certificate.SharedKeys.v26184, maskMove38), (EN.Certificate.SharedKeys.v26864, maskMove40), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v24272, maskMove58), (EN.Certificate.SharedKeys.v24337, maskMove60), (EN.Certificate.SharedKeys.v26722, maskMove18), (EN.Certificate.SharedKeys.v26854, maskMove20), (EN.Certificate.SharedKeys.v26732, maskMove42), (EN.Certificate.SharedKeys.v26864, maskMove44), (EN.Certificate.SharedKeys.v30752, maskMove22), (EN.Certificate.SharedKeys.v30792, maskMove24), (EN.Certificate.SharedKeys.v31334, maskMove54), (EN.Certificate.SharedKeys.v31368, maskMove56), (EN.Certificate.SharedKeys.v31448, maskMove26), (EN.Certificate.SharedKeys.v31503, maskMove28), (EN.Certificate.SharedKeys.v31455, maskMove46), (EN.Certificate.SharedKeys.v31509, maskMove48), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-434193) 8388608, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05845, maskMove109), (EN.Certificate.SharedKeys.v16469, maskMove110), (EN.Certificate.SharedKeys.v17240, maskMove111), (EN.Certificate.SharedKeys.v18516, maskMove2), (EN.Certificate.SharedKeys.v19338, maskMove4), (EN.Certificate.SharedKeys.v18525, maskMove34), (EN.Certificate.SharedKeys.v19345, maskMove36), (EN.Certificate.SharedKeys.v22582, maskMove6), (EN.Certificate.SharedKeys.v23172, maskMove8), (EN.Certificate.SharedKeys.v22332, maskMove50), (EN.Certificate.SharedKeys.v24337, maskMove52), (EN.Certificate.SharedKeys.v26165, maskMove10), (EN.Certificate.SharedKeys.v26854, maskMove12), (EN.Certificate.SharedKeys.v26184, maskMove38), (EN.Certificate.SharedKeys.v26864, maskMove40), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v24272, maskMove58), (EN.Certificate.SharedKeys.v24337, maskMove60), (EN.Certificate.SharedKeys.v26722, maskMove18), (EN.Certificate.SharedKeys.v26854, maskMove20), (EN.Certificate.SharedKeys.v26732, maskMove42), (EN.Certificate.SharedKeys.v26864, maskMove44), (EN.Certificate.SharedKeys.v30752, maskMove22), (EN.Certificate.SharedKeys.v30792, maskMove24), (EN.Certificate.SharedKeys.v31334, maskMove54), (EN.Certificate.SharedKeys.v31368, maskMove56), (EN.Certificate.SharedKeys.v31448, maskMove26), (EN.Certificate.SharedKeys.v31503, maskMove28), (EN.Certificate.SharedKeys.v31455, maskMove46), (EN.Certificate.SharedKeys.v31509, maskMove48), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (2760845) 67108864, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05844, maskMove109), (EN.Certificate.SharedKeys.v17943, maskMove1), (EN.Certificate.SharedKeys.v18516, maskMove2), (EN.Certificate.SharedKeys.v18516, maskMove3), (EN.Certificate.SharedKeys.v19338, maskMove4), (EN.Certificate.SharedKeys.v22486, maskMove5), (EN.Certificate.SharedKeys.v22582, maskMove6), (EN.Certificate.SharedKeys.v22582, maskMove7), (EN.Certificate.SharedKeys.v23172, maskMove8), (EN.Certificate.SharedKeys.v25985, maskMove9), (EN.Certificate.SharedKeys.v26165, maskMove10), (EN.Certificate.SharedKeys.v26722, maskMove11), (EN.Certificate.SharedKeys.v26854, maskMove12), (EN.Certificate.SharedKeys.v30305, maskMove13), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30752, maskMove15), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v25985, maskMove17), (EN.Certificate.SharedKeys.v26722, maskMove18), (EN.Certificate.SharedKeys.v26165, maskMove19), (EN.Certificate.SharedKeys.v26854, maskMove20), (EN.Certificate.SharedKeys.v30305, maskMove21), (EN.Certificate.SharedKeys.v30752, maskMove22), (EN.Certificate.SharedKeys.v30338, maskMove23), (EN.Certificate.SharedKeys.v30792, maskMove24), (EN.Certificate.SharedKeys.v31394, maskMove25), (EN.Certificate.SharedKeys.v31448, maskMove26), (EN.Certificate.SharedKeys.v31448, maskMove27), (EN.Certificate.SharedKeys.v31503, maskMove28), (EN.Certificate.SharedKeys.v31533, maskMove29), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31577, maskMove31), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06320
end
