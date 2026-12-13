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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P024
public import ENReplay.Keys.P027

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[1, 4, 0, 6, 3, 2, 5], #[2, 0, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 4, 0, 1, 3], #[3, 4, 1, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[5, 3, 2, 1, 0, 4], #[4, 3, 2, 1, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[4, 5, 1, 3, 0, 2], #[4, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[1, 3, 0, 4, 2, 5, 6], #[2, 0, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 4, 3, 1, 0, 5, 6], #[4, 3, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[3, 6, 1, 4, 0, 2, 5], #[4, 2, 5, 0, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[5, 4, 2, 1, 0, 3], #[4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-411843) 4194304, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05467, maskMove0), (EN.Certificate.SharedKeys.v24473, maskMove1), (EN.Certificate.SharedKeys.v24555, maskMove2), (EN.Certificate.SharedKeys.v24856, maskMove3), (EN.Certificate.SharedKeys.v24921, maskMove4), (EN.Certificate.SharedKeys.v24856, maskMove5), (EN.Certificate.SharedKeys.v24921, maskMove6), (EN.Certificate.SharedKeys.v27296, maskMove7), (EN.Certificate.SharedKeys.v27332, maskMove8), (EN.Certificate.SharedKeys.v27461, maskMove9), (EN.Certificate.SharedKeys.v27540, maskMove10), (EN.Certificate.SharedKeys.v27766, maskMove11), (EN.Certificate.SharedKeys.v27853, maskMove12), (EN.Certificate.SharedKeys.v28472, maskMove13), (EN.Certificate.SharedKeys.v28527, maskMove14), (EN.Certificate.SharedKeys.v29131, maskMove15), (EN.Certificate.SharedKeys.v29197, maskMove16), (EN.Certificate.SharedKeys.v27461, maskMove17), (EN.Certificate.SharedKeys.v27540, maskMove18), (EN.Certificate.SharedKeys.v28472, maskMove19), (EN.Certificate.SharedKeys.v28527, maskMove20), (EN.Certificate.SharedKeys.v27766, maskMove21), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v29131, maskMove23), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v29673, maskMove25), (EN.Certificate.SharedKeys.v29695, maskMove26), (EN.Certificate.SharedKeys.v29748, maskMove27), (EN.Certificate.SharedKeys.v29814, maskMove28), (EN.Certificate.SharedKeys.v29748, maskMove29), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29854, maskMove31), (EN.Certificate.SharedKeys.v29900, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-460109) 16777216, #[(⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02533, maskMove33), (EN.Certificate.SharedKeys.v05477, maskMove34), (EN.Certificate.SharedKeys.v07575, maskMove35), (EN.Certificate.SharedKeys.v09611, maskMove36), (EN.Certificate.SharedKeys.v10317, maskMove37), (EN.Certificate.SharedKeys.v09572, maskMove38), (EN.Certificate.SharedKeys.v12763, maskMove39), (EN.Certificate.SharedKeys.v12808, maskMove40), (EN.Certificate.SharedKeys.v13529, maskMove41), (EN.Certificate.SharedKeys.v07592, maskMove42), (EN.Certificate.SharedKeys.v10372, maskMove43), (EN.Certificate.SharedKeys.v12809, maskMove44), (EN.Certificate.SharedKeys.v13531, maskMove45), (EN.Certificate.SharedKeys.v10352, maskMove46), (EN.Certificate.SharedKeys.v13564, maskMove47), (EN.Certificate.SharedKeys.v13575, maskMove48), (EN.Certificate.SharedKeys.v14641, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (706597) 16777216, #[(⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02537, maskMove33), (EN.Certificate.SharedKeys.v05419, maskMove0), (EN.Certificate.SharedKeys.v07574, maskMove50), (EN.Certificate.SharedKeys.v07575, maskMove35), (EN.Certificate.SharedKeys.v10317, maskMove37), (EN.Certificate.SharedKeys.v09516, maskMove51), (EN.Certificate.SharedKeys.v10368, maskMove52), (EN.Certificate.SharedKeys.v12763, maskMove39), (EN.Certificate.SharedKeys.v13529, maskMove41), (EN.Certificate.SharedKeys.v09517, maskMove53), (EN.Certificate.SharedKeys.v12764, maskMove54), (EN.Certificate.SharedKeys.v10372, maskMove43), (EN.Certificate.SharedKeys.v13531, maskMove45), (EN.Certificate.SharedKeys.v12781, maskMove55), (EN.Certificate.SharedKeys.v13560, maskMove56), (EN.Certificate.SharedKeys.v13564, maskMove47), (EN.Certificate.SharedKeys.v14641, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (44575) 2097152, #[(⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02531, maskMove33), (EN.Certificate.SharedKeys.v05447, maskMove57), (EN.Certificate.SharedKeys.v09517, maskMove53), (EN.Certificate.SharedKeys.v09570, maskMove58), (EN.Certificate.SharedKeys.v12764, maskMove54), (EN.Certificate.SharedKeys.v07592, maskMove42), (EN.Certificate.SharedKeys.v10372, maskMove43), (EN.Certificate.SharedKeys.v12809, maskMove44), (EN.Certificate.SharedKeys.v13531, maskMove45), (EN.Certificate.SharedKeys.v07610, maskMove59), (EN.Certificate.SharedKeys.v12781, maskMove55), (EN.Certificate.SharedKeys.v10348, maskMove60), (EN.Certificate.SharedKeys.v13560, maskMove56), (EN.Certificate.SharedKeys.v10352, maskMove46), (EN.Certificate.SharedKeys.v13564, maskMove47), (EN.Certificate.SharedKeys.v13575, maskMove48), (EN.Certificate.SharedKeys.v14641, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-11080267) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02534, maskMove33), (EN.Certificate.SharedKeys.v05474, maskMove61), (EN.Certificate.SharedKeys.v07574, maskMove50), (EN.Certificate.SharedKeys.v09611, maskMove36), (EN.Certificate.SharedKeys.v10317, maskMove37), (EN.Certificate.SharedKeys.v07589, maskMove62), (EN.Certificate.SharedKeys.v10368, maskMove52), (EN.Certificate.SharedKeys.v12808, maskMove40), (EN.Certificate.SharedKeys.v13529, maskMove41), (EN.Certificate.SharedKeys.v09570, maskMove58), (EN.Certificate.SharedKeys.v12764, maskMove54), (EN.Certificate.SharedKeys.v12809, maskMove44), (EN.Certificate.SharedKeys.v13531, maskMove45), (EN.Certificate.SharedKeys.v10348, maskMove60), (EN.Certificate.SharedKeys.v13560, maskMove56), (EN.Certificate.SharedKeys.v13575, maskMove48), (EN.Certificate.SharedKeys.v14641, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6549821) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02532, maskMove33), (EN.Certificate.SharedKeys.v05444, maskMove63), (EN.Certificate.SharedKeys.v09516, maskMove51), (EN.Certificate.SharedKeys.v07589, maskMove62), (EN.Certificate.SharedKeys.v10368, maskMove52), (EN.Certificate.SharedKeys.v09572, maskMove38), (EN.Certificate.SharedKeys.v12763, maskMove39), (EN.Certificate.SharedKeys.v12808, maskMove40), (EN.Certificate.SharedKeys.v13529, maskMove41), (EN.Certificate.SharedKeys.v07610, maskMove59), (EN.Certificate.SharedKeys.v12781, maskMove55), (EN.Certificate.SharedKeys.v10348, maskMove60), (EN.Certificate.SharedKeys.v13560, maskMove56), (EN.Certificate.SharedKeys.v10352, maskMove46), (EN.Certificate.SharedKeys.v13564, maskMove47), (EN.Certificate.SharedKeys.v13575, maskMove48), (EN.Certificate.SharedKeys.v14641, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (479) 8192, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05477, maskMove0), (EN.Certificate.SharedKeys.v16344, maskMove64), (EN.Certificate.SharedKeys.v17129, maskMove65), (EN.Certificate.SharedKeys.v17130, maskMove66), (EN.Certificate.SharedKeys.v18729, maskMove67), (EN.Certificate.SharedKeys.v18250, maskMove68), (EN.Certificate.SharedKeys.v19134, maskMove69), (EN.Certificate.SharedKeys.v22347, maskMove70), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v18244, maskMove72), (EN.Certificate.SharedKeys.v22348, maskMove73), (EN.Certificate.SharedKeys.v19136, maskMove74), (EN.Certificate.SharedKeys.v22999, maskMove75), (EN.Certificate.SharedKeys.v25693, maskMove76), (EN.Certificate.SharedKeys.v26202, maskMove77), (EN.Certificate.SharedKeys.v26205, maskMove78), (EN.Certificate.SharedKeys.v27049, maskMove79), (EN.Certificate.SharedKeys.v24556, maskMove2), (EN.Certificate.SharedKeys.v24922, maskMove4), (EN.Certificate.SharedKeys.v24924, maskMove6), (EN.Certificate.SharedKeys.v27333, maskMove8), (EN.Certificate.SharedKeys.v27541, maskMove10), (EN.Certificate.SharedKeys.v27854, maskMove12), (EN.Certificate.SharedKeys.v28528, maskMove14), (EN.Certificate.SharedKeys.v29198, maskMove16), (EN.Certificate.SharedKeys.v27544, maskMove18), (EN.Certificate.SharedKeys.v28529, maskMove20), (EN.Certificate.SharedKeys.v27857, maskMove22), (EN.Certificate.SharedKeys.v29199, maskMove24), (EN.Certificate.SharedKeys.v29696, maskMove26), (EN.Certificate.SharedKeys.v29815, maskMove28), (EN.Certificate.SharedKeys.v29816, maskMove30), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (463091) 16777216, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05476, maskMove0), (EN.Certificate.SharedKeys.v16897, maskMove80), (EN.Certificate.SharedKeys.v17129, maskMove65), (EN.Certificate.SharedKeys.v18626, maskMove81), (EN.Certificate.SharedKeys.v18729, maskMove67), (EN.Certificate.SharedKeys.v18979, maskMove82), (EN.Certificate.SharedKeys.v19134, maskMove69), (EN.Certificate.SharedKeys.v22905, maskMove83), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v22168, maskMove84), (EN.Certificate.SharedKeys.v22348, maskMove73), (EN.Certificate.SharedKeys.v22907, maskMove85), (EN.Certificate.SharedKeys.v22999, maskMove75), (EN.Certificate.SharedKeys.v26092, maskMove86), (EN.Certificate.SharedKeys.v26202, maskMove77), (EN.Certificate.SharedKeys.v27011, maskMove87), (EN.Certificate.SharedKeys.v27049, maskMove79), (EN.Certificate.SharedKeys.v24858, maskMove3), (EN.Certificate.SharedKeys.v24922, maskMove4), (EN.Certificate.SharedKeys.v27298, maskMove7), (EN.Certificate.SharedKeys.v27333, maskMove8), (EN.Certificate.SharedKeys.v27767, maskMove11), (EN.Certificate.SharedKeys.v27854, maskMove12), (EN.Certificate.SharedKeys.v29132, maskMove15), (EN.Certificate.SharedKeys.v29198, maskMove16), (EN.Certificate.SharedKeys.v28474, maskMove19), (EN.Certificate.SharedKeys.v28529, maskMove20), (EN.Certificate.SharedKeys.v29133, maskMove23), (EN.Certificate.SharedKeys.v29199, maskMove24), (EN.Certificate.SharedKeys.v29749, maskMove27), (EN.Certificate.SharedKeys.v29815, maskMove28), (EN.Certificate.SharedKeys.v29855, maskMove31), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2206203) 67108864, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05475, maskMove0), (EN.Certificate.SharedKeys.v16902, maskMove88), (EN.Certificate.SharedKeys.v17130, maskMove66), (EN.Certificate.SharedKeys.v18626, maskMove81), (EN.Certificate.SharedKeys.v18729, maskMove67), (EN.Certificate.SharedKeys.v22167, maskMove89), (EN.Certificate.SharedKeys.v22347, maskMove70), (EN.Certificate.SharedKeys.v22905, maskMove83), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v18980, maskMove90), (EN.Certificate.SharedKeys.v19136, maskMove74), (EN.Certificate.SharedKeys.v22907, maskMove85), (EN.Certificate.SharedKeys.v22999, maskMove75), (EN.Certificate.SharedKeys.v26095, maskMove91), (EN.Certificate.SharedKeys.v26205, maskMove78), (EN.Certificate.SharedKeys.v27011, maskMove87), (EN.Certificate.SharedKeys.v27049, maskMove79), (EN.Certificate.SharedKeys.v24863, maskMove5), (EN.Certificate.SharedKeys.v24924, maskMove6), (EN.Certificate.SharedKeys.v27298, maskMove7), (EN.Certificate.SharedKeys.v27333, maskMove8), (EN.Certificate.SharedKeys.v28473, maskMove13), (EN.Certificate.SharedKeys.v28528, maskMove14), (EN.Certificate.SharedKeys.v29132, maskMove15), (EN.Certificate.SharedKeys.v29198, maskMove16), (EN.Certificate.SharedKeys.v27771, maskMove21), (EN.Certificate.SharedKeys.v27857, maskMove22), (EN.Certificate.SharedKeys.v29133, maskMove23), (EN.Certificate.SharedKeys.v29199, maskMove24), (EN.Certificate.SharedKeys.v29750, maskMove29), (EN.Certificate.SharedKeys.v29816, maskMove30), (EN.Certificate.SharedKeys.v29855, maskMove31), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3845165) 67108864, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05474, maskMove0), (EN.Certificate.SharedKeys.v17990, maskMove92), (EN.Certificate.SharedKeys.v18250, maskMove68), (EN.Certificate.SharedKeys.v18979, maskMove82), (EN.Certificate.SharedKeys.v19134, maskMove69), (EN.Certificate.SharedKeys.v22167, maskMove89), (EN.Certificate.SharedKeys.v22347, maskMove70), (EN.Certificate.SharedKeys.v22905, maskMove83), (EN.Certificate.SharedKeys.v22996, maskMove71), (EN.Certificate.SharedKeys.v24640, maskMove93), (EN.Certificate.SharedKeys.v25693, maskMove76), (EN.Certificate.SharedKeys.v26092, maskMove86), (EN.Certificate.SharedKeys.v26202, maskMove77), (EN.Certificate.SharedKeys.v26095, maskMove91), (EN.Certificate.SharedKeys.v26205, maskMove78), (EN.Certificate.SharedKeys.v27011, maskMove87), (EN.Certificate.SharedKeys.v27049, maskMove79), (EN.Certificate.SharedKeys.v27462, maskMove94), (EN.Certificate.SharedKeys.v27541, maskMove10), (EN.Certificate.SharedKeys.v27767, maskMove11), (EN.Certificate.SharedKeys.v27854, maskMove12), (EN.Certificate.SharedKeys.v28473, maskMove13), (EN.Certificate.SharedKeys.v28528, maskMove14), (EN.Certificate.SharedKeys.v29132, maskMove15), (EN.Certificate.SharedKeys.v29198, maskMove16), (EN.Certificate.SharedKeys.v29674, maskMove25), (EN.Certificate.SharedKeys.v29696, maskMove26), (EN.Certificate.SharedKeys.v29749, maskMove27), (EN.Certificate.SharedKeys.v29815, maskMove28), (EN.Certificate.SharedKeys.v29750, maskMove29), (EN.Certificate.SharedKeys.v29816, maskMove30), (EN.Certificate.SharedKeys.v29855, maskMove31), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-995619) 8388608, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05473, maskMove0), (EN.Certificate.SharedKeys.v17984, maskMove95), (EN.Certificate.SharedKeys.v18244, maskMove72), (EN.Certificate.SharedKeys.v22168, maskMove84), (EN.Certificate.SharedKeys.v22348, maskMove73), (EN.Certificate.SharedKeys.v18980, maskMove90), (EN.Certificate.SharedKeys.v19136, maskMove74), (EN.Certificate.SharedKeys.v22907, maskMove85), (EN.Certificate.SharedKeys.v22999, maskMove75), (EN.Certificate.SharedKeys.v24640, maskMove93), (EN.Certificate.SharedKeys.v25693, maskMove76), (EN.Certificate.SharedKeys.v26092, maskMove86), (EN.Certificate.SharedKeys.v26202, maskMove77), (EN.Certificate.SharedKeys.v26095, maskMove91), (EN.Certificate.SharedKeys.v26205, maskMove78), (EN.Certificate.SharedKeys.v27011, maskMove87), (EN.Certificate.SharedKeys.v27049, maskMove79), (EN.Certificate.SharedKeys.v27458, maskMove96), (EN.Certificate.SharedKeys.v27544, maskMove18), (EN.Certificate.SharedKeys.v28474, maskMove19), (EN.Certificate.SharedKeys.v28529, maskMove20), (EN.Certificate.SharedKeys.v27771, maskMove21), (EN.Certificate.SharedKeys.v27857, maskMove22), (EN.Certificate.SharedKeys.v29133, maskMove23), (EN.Certificate.SharedKeys.v29199, maskMove24), (EN.Certificate.SharedKeys.v29674, maskMove25), (EN.Certificate.SharedKeys.v29696, maskMove26), (EN.Certificate.SharedKeys.v29749, maskMove27), (EN.Certificate.SharedKeys.v29815, maskMove28), (EN.Certificate.SharedKeys.v29750, maskMove29), (EN.Certificate.SharedKeys.v29816, maskMove30), (EN.Certificate.SharedKeys.v29855, maskMove31), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (5216095) 67108864, #[(⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05472, maskMove0), (EN.Certificate.SharedKeys.v24474, maskMove1), (EN.Certificate.SharedKeys.v24556, maskMove2), (EN.Certificate.SharedKeys.v24858, maskMove3), (EN.Certificate.SharedKeys.v24922, maskMove4), (EN.Certificate.SharedKeys.v24863, maskMove5), (EN.Certificate.SharedKeys.v24924, maskMove6), (EN.Certificate.SharedKeys.v27298, maskMove7), (EN.Certificate.SharedKeys.v27333, maskMove8), (EN.Certificate.SharedKeys.v27462, maskMove94), (EN.Certificate.SharedKeys.v27541, maskMove10), (EN.Certificate.SharedKeys.v27767, maskMove11), (EN.Certificate.SharedKeys.v27854, maskMove12), (EN.Certificate.SharedKeys.v28473, maskMove13), (EN.Certificate.SharedKeys.v28528, maskMove14), (EN.Certificate.SharedKeys.v29132, maskMove15), (EN.Certificate.SharedKeys.v29198, maskMove16), (EN.Certificate.SharedKeys.v27458, maskMove96), (EN.Certificate.SharedKeys.v27544, maskMove18), (EN.Certificate.SharedKeys.v28474, maskMove19), (EN.Certificate.SharedKeys.v28529, maskMove20), (EN.Certificate.SharedKeys.v27771, maskMove21), (EN.Certificate.SharedKeys.v27857, maskMove22), (EN.Certificate.SharedKeys.v29133, maskMove23), (EN.Certificate.SharedKeys.v29199, maskMove24), (EN.Certificate.SharedKeys.v29674, maskMove25), (EN.Certificate.SharedKeys.v29696, maskMove26), (EN.Certificate.SharedKeys.v29749, maskMove27), (EN.Certificate.SharedKeys.v29815, maskMove28), (EN.Certificate.SharedKeys.v29750, maskMove29), (EN.Certificate.SharedKeys.v29816, maskMove30), (EN.Certificate.SharedKeys.v29855, maskMove31), (EN.Certificate.SharedKeys.v29901, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2416539) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02515, maskMove33), (EN.Certificate.SharedKeys.v05484, maskMove97), (EN.Certificate.SharedKeys.v09539, maskMove53), (EN.Certificate.SharedKeys.v09605, maskMove98), (EN.Certificate.SharedKeys.v12798, maskMove99), (EN.Certificate.SharedKeys.v07626, maskMove100), (EN.Certificate.SharedKeys.v10403, maskMove43), (EN.Certificate.SharedKeys.v12821, maskMove101), (EN.Certificate.SharedKeys.v13568, maskMove45), (EN.Certificate.SharedKeys.v07599, maskMove59), (EN.Certificate.SharedKeys.v12750, maskMove55), (EN.Certificate.SharedKeys.v10311, maskMove60), (EN.Certificate.SharedKeys.v13522, maskMove56), (EN.Certificate.SharedKeys.v10405, maskMove102), (EN.Certificate.SharedKeys.v13622, maskMove103), (EN.Certificate.SharedKeys.v13571, maskMove48), (EN.Certificate.SharedKeys.v14635, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (910875) 16777216, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02517, maskMove33), (EN.Certificate.SharedKeys.v05413, maskMove63), (EN.Certificate.SharedKeys.v09510, maskMove51), (EN.Certificate.SharedKeys.v07567, maskMove104), (EN.Certificate.SharedKeys.v10355, maskMove52), (EN.Certificate.SharedKeys.v09538, maskMove38), (EN.Certificate.SharedKeys.v12747, maskMove39), (EN.Certificate.SharedKeys.v12800, maskMove105), (EN.Certificate.SharedKeys.v13520, maskMove41), (EN.Certificate.SharedKeys.v07599, maskMove59), (EN.Certificate.SharedKeys.v12750, maskMove55), (EN.Certificate.SharedKeys.v10311, maskMove60), (EN.Certificate.SharedKeys.v13522, maskMove56), (EN.Certificate.SharedKeys.v10405, maskMove102), (EN.Certificate.SharedKeys.v13622, maskMove103), (EN.Certificate.SharedKeys.v13571, maskMove48), (EN.Certificate.SharedKeys.v14635, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (486779) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02519, maskMove33), (EN.Certificate.SharedKeys.v05482, maskMove34), (EN.Certificate.SharedKeys.v07597, maskMove35), (EN.Certificate.SharedKeys.v09602, maskMove36), (EN.Certificate.SharedKeys.v10308, maskMove37), (EN.Certificate.SharedKeys.v09538, maskMove38), (EN.Certificate.SharedKeys.v12747, maskMove39), (EN.Certificate.SharedKeys.v12800, maskMove105), (EN.Certificate.SharedKeys.v13520, maskMove41), (EN.Certificate.SharedKeys.v07626, maskMove100), (EN.Certificate.SharedKeys.v10403, maskMove43), (EN.Certificate.SharedKeys.v12821, maskMove101), (EN.Certificate.SharedKeys.v13568, maskMove45), (EN.Certificate.SharedKeys.v10405, maskMove102), (EN.Certificate.SharedKeys.v13622, maskMove103), (EN.Certificate.SharedKeys.v13571, maskMove48), (EN.Certificate.SharedKeys.v14635, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3109649) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02522, maskMove33), (EN.Certificate.SharedKeys.v05468, maskMove61), (EN.Certificate.SharedKeys.v07565, maskMove106), (EN.Certificate.SharedKeys.v09602, maskMove36), (EN.Certificate.SharedKeys.v10308, maskMove37), (EN.Certificate.SharedKeys.v07567, maskMove104), (EN.Certificate.SharedKeys.v10355, maskMove52), (EN.Certificate.SharedKeys.v12800, maskMove105), (EN.Certificate.SharedKeys.v13520, maskMove41), (EN.Certificate.SharedKeys.v09605, maskMove98), (EN.Certificate.SharedKeys.v12798, maskMove99), (EN.Certificate.SharedKeys.v12821, maskMove101), (EN.Certificate.SharedKeys.v13568, maskMove45), (EN.Certificate.SharedKeys.v10311, maskMove60), (EN.Certificate.SharedKeys.v13522, maskMove56), (EN.Certificate.SharedKeys.v13571, maskMove48), (EN.Certificate.SharedKeys.v14635, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 4, 3, 1, 0, 5, 6], #[4, 3, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[3, 6, 1, 4, 0, 2, 5], #[4, 2, 5, 0, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-143079) 2097152, #[(⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02520, maskMove0), (EN.Certificate.SharedKeys.v05411, maskMove1), (EN.Certificate.SharedKeys.v07565, maskMove2), (EN.Certificate.SharedKeys.v07597, maskMove3), (EN.Certificate.SharedKeys.v10308, maskMove4), (EN.Certificate.SharedKeys.v09510, maskMove5), (EN.Certificate.SharedKeys.v10355, maskMove6), (EN.Certificate.SharedKeys.v12747, maskMove7), (EN.Certificate.SharedKeys.v13520, maskMove8), (EN.Certificate.SharedKeys.v09539, maskMove9), (EN.Certificate.SharedKeys.v12798, maskMove10), (EN.Certificate.SharedKeys.v10403, maskMove11), (EN.Certificate.SharedKeys.v13568, maskMove12), (EN.Certificate.SharedKeys.v12750, maskMove13), (EN.Certificate.SharedKeys.v13522, maskMove14), (EN.Certificate.SharedKeys.v13622, maskMove15), (EN.Certificate.SharedKeys.v14635, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1376053) 33554432, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05484, maskMove1), (EN.Certificate.SharedKeys.v16345, maskMove17), (EN.Certificate.SharedKeys.v17131, maskMove18), (EN.Certificate.SharedKeys.v17134, maskMove19), (EN.Certificate.SharedKeys.v18734, maskMove20), (EN.Certificate.SharedKeys.v18251, maskMove21), (EN.Certificate.SharedKeys.v19137, maskMove22), (EN.Certificate.SharedKeys.v22350, maskMove23), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v18242, maskMove25), (EN.Certificate.SharedKeys.v22353, maskMove26), (EN.Certificate.SharedKeys.v19142, maskMove27), (EN.Certificate.SharedKeys.v23009, maskMove28), (EN.Certificate.SharedKeys.v25691, maskMove29), (EN.Certificate.SharedKeys.v26206, maskMove30), (EN.Certificate.SharedKeys.v26215, maskMove31), (EN.Certificate.SharedKeys.v27050, maskMove32), (EN.Certificate.SharedKeys.v24558, maskMove33), (EN.Certificate.SharedKeys.v24925, maskMove34), (EN.Certificate.SharedKeys.v24930, maskMove35), (EN.Certificate.SharedKeys.v27334, maskMove36), (EN.Certificate.SharedKeys.v27545, maskMove37), (EN.Certificate.SharedKeys.v27858, maskMove38), (EN.Certificate.SharedKeys.v28530, maskMove39), (EN.Certificate.SharedKeys.v29200, maskMove40), (EN.Certificate.SharedKeys.v27554, maskMove41), (EN.Certificate.SharedKeys.v28532, maskMove42), (EN.Certificate.SharedKeys.v27867, maskMove43), (EN.Certificate.SharedKeys.v29202, maskMove44), (EN.Certificate.SharedKeys.v29697, maskMove45), (EN.Certificate.SharedKeys.v29817, maskMove46), (EN.Certificate.SharedKeys.v29819, maskMove47), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (29305) 67108864, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05483, maskMove1), (EN.Certificate.SharedKeys.v16903, maskMove49), (EN.Certificate.SharedKeys.v17131, maskMove18), (EN.Certificate.SharedKeys.v18631, maskMove50), (EN.Certificate.SharedKeys.v18734, maskMove20), (EN.Certificate.SharedKeys.v18982, maskMove51), (EN.Certificate.SharedKeys.v19137, maskMove22), (EN.Certificate.SharedKeys.v22909, maskMove52), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v22175, maskMove53), (EN.Certificate.SharedKeys.v22353, maskMove26), (EN.Certificate.SharedKeys.v22914, maskMove54), (EN.Certificate.SharedKeys.v23009, maskMove28), (EN.Certificate.SharedKeys.v26096, maskMove55), (EN.Certificate.SharedKeys.v26206, maskMove30), (EN.Certificate.SharedKeys.v27012, maskMove56), (EN.Certificate.SharedKeys.v27050, maskMove32), (EN.Certificate.SharedKeys.v24864, maskMove57), (EN.Certificate.SharedKeys.v24925, maskMove34), (EN.Certificate.SharedKeys.v27300, maskMove58), (EN.Certificate.SharedKeys.v27334, maskMove36), (EN.Certificate.SharedKeys.v27773, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove38), (EN.Certificate.SharedKeys.v29134, maskMove60), (EN.Certificate.SharedKeys.v29200, maskMove40), (EN.Certificate.SharedKeys.v28477, maskMove61), (EN.Certificate.SharedKeys.v28532, maskMove42), (EN.Certificate.SharedKeys.v29136, maskMove62), (EN.Certificate.SharedKeys.v29202, maskMove44), (EN.Certificate.SharedKeys.v29751, maskMove63), (EN.Certificate.SharedKeys.v29817, maskMove46), (EN.Certificate.SharedKeys.v29856, maskMove64), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1146395) 33554432, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05482, maskMove1), (EN.Certificate.SharedKeys.v16911, maskMove65), (EN.Certificate.SharedKeys.v17134, maskMove19), (EN.Certificate.SharedKeys.v18631, maskMove50), (EN.Certificate.SharedKeys.v18734, maskMove20), (EN.Certificate.SharedKeys.v22171, maskMove66), (EN.Certificate.SharedKeys.v22350, maskMove23), (EN.Certificate.SharedKeys.v22909, maskMove52), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v18984, maskMove67), (EN.Certificate.SharedKeys.v19142, maskMove27), (EN.Certificate.SharedKeys.v22914, maskMove54), (EN.Certificate.SharedKeys.v23009, maskMove28), (EN.Certificate.SharedKeys.v26105, maskMove68), (EN.Certificate.SharedKeys.v26215, maskMove31), (EN.Certificate.SharedKeys.v27012, maskMove56), (EN.Certificate.SharedKeys.v27050, maskMove32), (EN.Certificate.SharedKeys.v24867, maskMove69), (EN.Certificate.SharedKeys.v24930, maskMove35), (EN.Certificate.SharedKeys.v27300, maskMove58), (EN.Certificate.SharedKeys.v27334, maskMove36), (EN.Certificate.SharedKeys.v28475, maskMove70), (EN.Certificate.SharedKeys.v28530, maskMove39), (EN.Certificate.SharedKeys.v29134, maskMove60), (EN.Certificate.SharedKeys.v29200, maskMove40), (EN.Certificate.SharedKeys.v27780, maskMove71), (EN.Certificate.SharedKeys.v27867, maskMove43), (EN.Certificate.SharedKeys.v29136, maskMove62), (EN.Certificate.SharedKeys.v29202, maskMove44), (EN.Certificate.SharedKeys.v29753, maskMove72), (EN.Certificate.SharedKeys.v29819, maskMove47), (EN.Certificate.SharedKeys.v29856, maskMove64), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5935569) 33554432, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05481, maskMove1), (EN.Certificate.SharedKeys.v17989, maskMove73), (EN.Certificate.SharedKeys.v18251, maskMove21), (EN.Certificate.SharedKeys.v18982, maskMove51), (EN.Certificate.SharedKeys.v19137, maskMove22), (EN.Certificate.SharedKeys.v22171, maskMove66), (EN.Certificate.SharedKeys.v22350, maskMove23), (EN.Certificate.SharedKeys.v22909, maskMove52), (EN.Certificate.SharedKeys.v23000, maskMove24), (EN.Certificate.SharedKeys.v24635, maskMove74), (EN.Certificate.SharedKeys.v25691, maskMove29), (EN.Certificate.SharedKeys.v26096, maskMove55), (EN.Certificate.SharedKeys.v26206, maskMove30), (EN.Certificate.SharedKeys.v26105, maskMove68), (EN.Certificate.SharedKeys.v26215, maskMove31), (EN.Certificate.SharedKeys.v27012, maskMove56), (EN.Certificate.SharedKeys.v27050, maskMove32), (EN.Certificate.SharedKeys.v27461, maskMove75), (EN.Certificate.SharedKeys.v27545, maskMove37), (EN.Certificate.SharedKeys.v27773, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove38), (EN.Certificate.SharedKeys.v28475, maskMove70), (EN.Certificate.SharedKeys.v28530, maskMove39), (EN.Certificate.SharedKeys.v29134, maskMove60), (EN.Certificate.SharedKeys.v29200, maskMove40), (EN.Certificate.SharedKeys.v29675, maskMove76), (EN.Certificate.SharedKeys.v29697, maskMove45), (EN.Certificate.SharedKeys.v29751, maskMove63), (EN.Certificate.SharedKeys.v29817, maskMove46), (EN.Certificate.SharedKeys.v29753, maskMove72), (EN.Certificate.SharedKeys.v29819, maskMove47), (EN.Certificate.SharedKeys.v29856, maskMove64), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1147009) 67108864, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05480, maskMove1), (EN.Certificate.SharedKeys.v17979, maskMove77), (EN.Certificate.SharedKeys.v18242, maskMove25), (EN.Certificate.SharedKeys.v22175, maskMove53), (EN.Certificate.SharedKeys.v22353, maskMove26), (EN.Certificate.SharedKeys.v18984, maskMove67), (EN.Certificate.SharedKeys.v19142, maskMove27), (EN.Certificate.SharedKeys.v22914, maskMove54), (EN.Certificate.SharedKeys.v23009, maskMove28), (EN.Certificate.SharedKeys.v24635, maskMove74), (EN.Certificate.SharedKeys.v25691, maskMove29), (EN.Certificate.SharedKeys.v26096, maskMove55), (EN.Certificate.SharedKeys.v26206, maskMove30), (EN.Certificate.SharedKeys.v26105, maskMove68), (EN.Certificate.SharedKeys.v26215, maskMove31), (EN.Certificate.SharedKeys.v27012, maskMove56), (EN.Certificate.SharedKeys.v27050, maskMove32), (EN.Certificate.SharedKeys.v27456, maskMove78), (EN.Certificate.SharedKeys.v27554, maskMove41), (EN.Certificate.SharedKeys.v28477, maskMove61), (EN.Certificate.SharedKeys.v28532, maskMove42), (EN.Certificate.SharedKeys.v27780, maskMove71), (EN.Certificate.SharedKeys.v27867, maskMove43), (EN.Certificate.SharedKeys.v29136, maskMove62), (EN.Certificate.SharedKeys.v29202, maskMove44), (EN.Certificate.SharedKeys.v29675, maskMove76), (EN.Certificate.SharedKeys.v29697, maskMove45), (EN.Certificate.SharedKeys.v29751, maskMove63), (EN.Certificate.SharedKeys.v29817, maskMove46), (EN.Certificate.SharedKeys.v29753, maskMove72), (EN.Certificate.SharedKeys.v29819, maskMove47), (EN.Certificate.SharedKeys.v29856, maskMove64), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (3037021) 67108864, #[(⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05479, maskMove1), (EN.Certificate.SharedKeys.v24476, maskMove79), (EN.Certificate.SharedKeys.v24558, maskMove33), (EN.Certificate.SharedKeys.v24864, maskMove57), (EN.Certificate.SharedKeys.v24925, maskMove34), (EN.Certificate.SharedKeys.v24867, maskMove69), (EN.Certificate.SharedKeys.v24930, maskMove35), (EN.Certificate.SharedKeys.v27300, maskMove58), (EN.Certificate.SharedKeys.v27334, maskMove36), (EN.Certificate.SharedKeys.v27461, maskMove75), (EN.Certificate.SharedKeys.v27545, maskMove37), (EN.Certificate.SharedKeys.v27773, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove38), (EN.Certificate.SharedKeys.v28475, maskMove70), (EN.Certificate.SharedKeys.v28530, maskMove39), (EN.Certificate.SharedKeys.v29134, maskMove60), (EN.Certificate.SharedKeys.v29200, maskMove40), (EN.Certificate.SharedKeys.v27456, maskMove78), (EN.Certificate.SharedKeys.v27554, maskMove41), (EN.Certificate.SharedKeys.v28477, maskMove61), (EN.Certificate.SharedKeys.v28532, maskMove42), (EN.Certificate.SharedKeys.v27780, maskMove71), (EN.Certificate.SharedKeys.v27867, maskMove43), (EN.Certificate.SharedKeys.v29136, maskMove62), (EN.Certificate.SharedKeys.v29202, maskMove44), (EN.Certificate.SharedKeys.v29675, maskMove76), (EN.Certificate.SharedKeys.v29697, maskMove45), (EN.Certificate.SharedKeys.v29751, maskMove63), (EN.Certificate.SharedKeys.v29817, maskMove46), (EN.Certificate.SharedKeys.v29753, maskMove72), (EN.Certificate.SharedKeys.v29819, maskMove47), (EN.Certificate.SharedKeys.v29856, maskMove64), (EN.Certificate.SharedKeys.v29902, maskMove48)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2997781) 67108864, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 700, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02541, maskMove80), (EN.Certificate.SharedKeys.v05489, maskMove81), (EN.Certificate.SharedKeys.v09565, maskMove9), (EN.Certificate.SharedKeys.v09565, maskMove82), (EN.Certificate.SharedKeys.v12804, maskMove10), (EN.Certificate.SharedKeys.v07621, maskMove83), (EN.Certificate.SharedKeys.v10337, maskMove11), (EN.Certificate.SharedKeys.v12777, maskMove84), (EN.Certificate.SharedKeys.v13541, maskMove85), (EN.Certificate.SharedKeys.v07621, maskMove86), (EN.Certificate.SharedKeys.v12777, maskMove13), (EN.Certificate.SharedKeys.v10337, maskMove87), (EN.Certificate.SharedKeys.v13541, maskMove14), (EN.Certificate.SharedKeys.v10410, maskMove88), (EN.Certificate.SharedKeys.v13597, maskMove15), (EN.Certificate.SharedKeys.v13597, maskMove89), (EN.Certificate.SharedKeys.v14645, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (896683) 33554432, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02543, maskMove90), (EN.Certificate.SharedKeys.v05439, maskMove91), (EN.Certificate.SharedKeys.v07585, maskMove92), (EN.Certificate.SharedKeys.v09529, maskMove93), (EN.Certificate.SharedKeys.v10320, maskMove4), (EN.Certificate.SharedKeys.v09551, maskMove94), (EN.Certificate.SharedKeys.v12767, maskMove7), (EN.Certificate.SharedKeys.v12767, maskMove95), (EN.Certificate.SharedKeys.v13534, maskMove8), (EN.Certificate.SharedKeys.v07621, maskMove83), (EN.Certificate.SharedKeys.v10337, maskMove11), (EN.Certificate.SharedKeys.v12777, maskMove84), (EN.Certificate.SharedKeys.v13541, maskMove85), (EN.Certificate.SharedKeys.v10410, maskMove88), (EN.Certificate.SharedKeys.v13597, maskMove15), (EN.Certificate.SharedKeys.v13597, maskMove89), (EN.Certificate.SharedKeys.v14645, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (896683) 33554432, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02543, maskMove90), (EN.Certificate.SharedKeys.v05439, maskMove91), (EN.Certificate.SharedKeys.v07585, maskMove92), (EN.Certificate.SharedKeys.v09529, maskMove93), (EN.Certificate.SharedKeys.v10320, maskMove4), (EN.Certificate.SharedKeys.v09551, maskMove94), (EN.Certificate.SharedKeys.v12767, maskMove7), (EN.Certificate.SharedKeys.v12767, maskMove95), (EN.Certificate.SharedKeys.v13534, maskMove8), (EN.Certificate.SharedKeys.v07621, maskMove83), (EN.Certificate.SharedKeys.v10337, maskMove11), (EN.Certificate.SharedKeys.v12777, maskMove84), (EN.Certificate.SharedKeys.v13541, maskMove85), (EN.Certificate.SharedKeys.v10410, maskMove88), (EN.Certificate.SharedKeys.v13597, maskMove15), (EN.Certificate.SharedKeys.v13597, maskMove89), (EN.Certificate.SharedKeys.v14645, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-9083511) 67108864, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02547, maskMove90), (EN.Certificate.SharedKeys.v05430, maskMove1), (EN.Certificate.SharedKeys.v07578, maskMove2), (EN.Certificate.SharedKeys.v07585, maskMove92), (EN.Certificate.SharedKeys.v10320, maskMove4), (EN.Certificate.SharedKeys.v09529, maskMove5), (EN.Certificate.SharedKeys.v10320, maskMove6), (EN.Certificate.SharedKeys.v12767, maskMove7), (EN.Certificate.SharedKeys.v13534, maskMove8), (EN.Certificate.SharedKeys.v09565, maskMove9), (EN.Certificate.SharedKeys.v12804, maskMove10), (EN.Certificate.SharedKeys.v10337, maskMove11), (EN.Certificate.SharedKeys.v13541, maskMove85), (EN.Certificate.SharedKeys.v12777, maskMove13), (EN.Certificate.SharedKeys.v13541, maskMove14), (EN.Certificate.SharedKeys.v13597, maskMove15), (EN.Certificate.SharedKeys.v14645, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-9083511) 67108864, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02547, maskMove90), (EN.Certificate.SharedKeys.v05430, maskMove1), (EN.Certificate.SharedKeys.v07578, maskMove2), (EN.Certificate.SharedKeys.v07585, maskMove92), (EN.Certificate.SharedKeys.v10320, maskMove4), (EN.Certificate.SharedKeys.v09529, maskMove5), (EN.Certificate.SharedKeys.v10320, maskMove6), (EN.Certificate.SharedKeys.v12767, maskMove7), (EN.Certificate.SharedKeys.v13534, maskMove8), (EN.Certificate.SharedKeys.v09565, maskMove9), (EN.Certificate.SharedKeys.v12804, maskMove10), (EN.Certificate.SharedKeys.v10337, maskMove11), (EN.Certificate.SharedKeys.v13541, maskMove85), (EN.Certificate.SharedKeys.v12777, maskMove13), (EN.Certificate.SharedKeys.v13541, maskMove14), (EN.Certificate.SharedKeys.v13597, maskMove15), (EN.Certificate.SharedKeys.v14645, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (886777) 16777216, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43821, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05489, maskMove1), (EN.Certificate.SharedKeys.v16346, maskMove17), (EN.Certificate.SharedKeys.v17133, maskMove18), (EN.Certificate.SharedKeys.v17133, maskMove19), (EN.Certificate.SharedKeys.v18735, maskMove20), (EN.Certificate.SharedKeys.v18245, maskMove21), (EN.Certificate.SharedKeys.v19139, maskMove22), (EN.Certificate.SharedKeys.v22351, maskMove23), (EN.Certificate.SharedKeys.v23003, maskMove24), (EN.Certificate.SharedKeys.v18245, maskMove25), (EN.Certificate.SharedKeys.v22351, maskMove26), (EN.Certificate.SharedKeys.v19139, maskMove27), (EN.Certificate.SharedKeys.v23003, maskMove28), (EN.Certificate.SharedKeys.v25692, maskMove96), (EN.Certificate.SharedKeys.v26209, maskMove30), (EN.Certificate.SharedKeys.v26209, maskMove31), (EN.Certificate.SharedKeys.v27051, maskMove32), (EN.Certificate.SharedKeys.v24559, maskMove33), (EN.Certificate.SharedKeys.v24927, maskMove34), (EN.Certificate.SharedKeys.v24927, maskMove35), (EN.Certificate.SharedKeys.v27335, maskMove36), (EN.Certificate.SharedKeys.v27548, maskMove37), (EN.Certificate.SharedKeys.v27861, maskMove38), (EN.Certificate.SharedKeys.v28531, maskMove39), (EN.Certificate.SharedKeys.v29201, maskMove40), (EN.Certificate.SharedKeys.v27548, maskMove41), (EN.Certificate.SharedKeys.v28531, maskMove42), (EN.Certificate.SharedKeys.v27861, maskMove43), (EN.Certificate.SharedKeys.v29201, maskMove44), (EN.Certificate.SharedKeys.v29698, maskMove45), (EN.Certificate.SharedKeys.v29818, maskMove46), (EN.Certificate.SharedKeys.v29818, maskMove47), (EN.Certificate.SharedKeys.v29903, maskMove48)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-53533) 16777216, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39540, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05488, maskMove97), (EN.Certificate.SharedKeys.v16907, maskMove49), (EN.Certificate.SharedKeys.v17133, maskMove18), (EN.Certificate.SharedKeys.v18632, maskMove50), (EN.Certificate.SharedKeys.v18735, maskMove20), (EN.Certificate.SharedKeys.v18983, maskMove51), (EN.Certificate.SharedKeys.v19139, maskMove22), (EN.Certificate.SharedKeys.v22911, maskMove52), (EN.Certificate.SharedKeys.v23003, maskMove24), (EN.Certificate.SharedKeys.v22172, maskMove53), (EN.Certificate.SharedKeys.v22351, maskMove26), (EN.Certificate.SharedKeys.v22911, maskMove54), (EN.Certificate.SharedKeys.v23003, maskMove28), (EN.Certificate.SharedKeys.v26099, maskMove55), (EN.Certificate.SharedKeys.v26209, maskMove30), (EN.Certificate.SharedKeys.v27013, maskMove56), (EN.Certificate.SharedKeys.v27051, maskMove32), (EN.Certificate.SharedKeys.v24866, maskMove98), (EN.Certificate.SharedKeys.v24927, maskMove34), (EN.Certificate.SharedKeys.v27301, maskMove58), (EN.Certificate.SharedKeys.v27335, maskMove36), (EN.Certificate.SharedKeys.v27776, maskMove59), (EN.Certificate.SharedKeys.v27861, maskMove38), (EN.Certificate.SharedKeys.v29135, maskMove60), (EN.Certificate.SharedKeys.v29201, maskMove40), (EN.Certificate.SharedKeys.v28476, maskMove61), (EN.Certificate.SharedKeys.v28531, maskMove42), (EN.Certificate.SharedKeys.v29135, maskMove62), (EN.Certificate.SharedKeys.v29201, maskMove44), (EN.Certificate.SharedKeys.v29752, maskMove63), (EN.Certificate.SharedKeys.v29818, maskMove46), (EN.Certificate.SharedKeys.v29857, maskMove64), (EN.Certificate.SharedKeys.v29903, maskMove48)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-53533) 16777216, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05488, maskMove97), (EN.Certificate.SharedKeys.v16907, maskMove49), (EN.Certificate.SharedKeys.v17133, maskMove18), (EN.Certificate.SharedKeys.v18632, maskMove50), (EN.Certificate.SharedKeys.v18735, maskMove20), (EN.Certificate.SharedKeys.v18983, maskMove51), (EN.Certificate.SharedKeys.v19139, maskMove22), (EN.Certificate.SharedKeys.v22911, maskMove52), (EN.Certificate.SharedKeys.v23003, maskMove24), (EN.Certificate.SharedKeys.v22172, maskMove53), (EN.Certificate.SharedKeys.v22351, maskMove26), (EN.Certificate.SharedKeys.v22911, maskMove54), (EN.Certificate.SharedKeys.v23003, maskMove28), (EN.Certificate.SharedKeys.v26099, maskMove55), (EN.Certificate.SharedKeys.v26209, maskMove30), (EN.Certificate.SharedKeys.v27013, maskMove56), (EN.Certificate.SharedKeys.v27051, maskMove32), (EN.Certificate.SharedKeys.v24866, maskMove98), (EN.Certificate.SharedKeys.v24927, maskMove34), (EN.Certificate.SharedKeys.v27301, maskMove58), (EN.Certificate.SharedKeys.v27335, maskMove36), (EN.Certificate.SharedKeys.v27776, maskMove59), (EN.Certificate.SharedKeys.v27861, maskMove38), (EN.Certificate.SharedKeys.v29135, maskMove60), (EN.Certificate.SharedKeys.v29201, maskMove40), (EN.Certificate.SharedKeys.v28476, maskMove61), (EN.Certificate.SharedKeys.v28531, maskMove42), (EN.Certificate.SharedKeys.v29135, maskMove62), (EN.Certificate.SharedKeys.v29201, maskMove44), (EN.Certificate.SharedKeys.v29752, maskMove63), (EN.Certificate.SharedKeys.v29818, maskMove46), (EN.Certificate.SharedKeys.v29857, maskMove64), (EN.Certificate.SharedKeys.v29903, maskMove48)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4265753) 16777216, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05487, maskMove97), (EN.Certificate.SharedKeys.v17983, maskMove73), (EN.Certificate.SharedKeys.v18245, maskMove21), (EN.Certificate.SharedKeys.v18983, maskMove51), (EN.Certificate.SharedKeys.v19139, maskMove22), (EN.Certificate.SharedKeys.v22172, maskMove66), (EN.Certificate.SharedKeys.v22351, maskMove23), (EN.Certificate.SharedKeys.v22911, maskMove52), (EN.Certificate.SharedKeys.v23003, maskMove24), (EN.Certificate.SharedKeys.v24637, maskMove99), (EN.Certificate.SharedKeys.v25692, maskMove96), (EN.Certificate.SharedKeys.v26099, maskMove55), (EN.Certificate.SharedKeys.v26209, maskMove30), (EN.Certificate.SharedKeys.v26099, maskMove68), (EN.Certificate.SharedKeys.v26209, maskMove31), (EN.Certificate.SharedKeys.v27013, maskMove56), (EN.Certificate.SharedKeys.v27051, maskMove32), (EN.Certificate.SharedKeys.v27457, maskMove75), (EN.Certificate.SharedKeys.v27548, maskMove37), (EN.Certificate.SharedKeys.v27776, maskMove59), (EN.Certificate.SharedKeys.v27861, maskMove38), (EN.Certificate.SharedKeys.v28476, maskMove70), (EN.Certificate.SharedKeys.v28531, maskMove39), (EN.Certificate.SharedKeys.v29135, maskMove60), (EN.Certificate.SharedKeys.v29201, maskMove40), (EN.Certificate.SharedKeys.v29676, maskMove76), (EN.Certificate.SharedKeys.v29698, maskMove45), (EN.Certificate.SharedKeys.v29752, maskMove63), (EN.Certificate.SharedKeys.v29818, maskMove46), (EN.Certificate.SharedKeys.v29752, maskMove72), (EN.Certificate.SharedKeys.v29818, maskMove47), (EN.Certificate.SharedKeys.v29857, maskMove64), (EN.Certificate.SharedKeys.v29903, maskMove48)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[1, 5, 0, 6, 2, 3, 4], #[2, 0, 4, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[3, 6, 1, 4, 0, 2, 5], #[4, 2, 5, 0, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4265753) 16777216, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05487, maskMove0), (EN.Certificate.SharedKeys.v17983, maskMove1), (EN.Certificate.SharedKeys.v18245, maskMove2), (EN.Certificate.SharedKeys.v18983, maskMove3), (EN.Certificate.SharedKeys.v19139, maskMove4), (EN.Certificate.SharedKeys.v22172, maskMove5), (EN.Certificate.SharedKeys.v22351, maskMove6), (EN.Certificate.SharedKeys.v22911, maskMove7), (EN.Certificate.SharedKeys.v23003, maskMove8), (EN.Certificate.SharedKeys.v24637, maskMove9), (EN.Certificate.SharedKeys.v25692, maskMove10), (EN.Certificate.SharedKeys.v26099, maskMove11), (EN.Certificate.SharedKeys.v26209, maskMove12), (EN.Certificate.SharedKeys.v26099, maskMove13), (EN.Certificate.SharedKeys.v26209, maskMove14), (EN.Certificate.SharedKeys.v27013, maskMove15), (EN.Certificate.SharedKeys.v27051, maskMove16), (EN.Certificate.SharedKeys.v27457, maskMove17), (EN.Certificate.SharedKeys.v27548, maskMove18), (EN.Certificate.SharedKeys.v27776, maskMove19), (EN.Certificate.SharedKeys.v27861, maskMove20), (EN.Certificate.SharedKeys.v28476, maskMove21), (EN.Certificate.SharedKeys.v28531, maskMove22), (EN.Certificate.SharedKeys.v29135, maskMove23), (EN.Certificate.SharedKeys.v29201, maskMove24), (EN.Certificate.SharedKeys.v29676, maskMove25), (EN.Certificate.SharedKeys.v29698, maskMove26), (EN.Certificate.SharedKeys.v29752, maskMove27), (EN.Certificate.SharedKeys.v29818, maskMove28), (EN.Certificate.SharedKeys.v29752, maskMove29), (EN.Certificate.SharedKeys.v29818, maskMove30), (EN.Certificate.SharedKeys.v29857, maskMove31), (EN.Certificate.SharedKeys.v29903, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-7953615) 33554432, #[(⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05486, maskMove33), (EN.Certificate.SharedKeys.v24477, maskMove34), (EN.Certificate.SharedKeys.v24559, maskMove35), (EN.Certificate.SharedKeys.v24866, maskMove36), (EN.Certificate.SharedKeys.v24927, maskMove37), (EN.Certificate.SharedKeys.v24866, maskMove38), (EN.Certificate.SharedKeys.v24927, maskMove39), (EN.Certificate.SharedKeys.v27301, maskMove40), (EN.Certificate.SharedKeys.v27335, maskMove41), (EN.Certificate.SharedKeys.v27457, maskMove17), (EN.Certificate.SharedKeys.v27548, maskMove18), (EN.Certificate.SharedKeys.v27776, maskMove19), (EN.Certificate.SharedKeys.v27861, maskMove20), (EN.Certificate.SharedKeys.v28476, maskMove21), (EN.Certificate.SharedKeys.v28531, maskMove22), (EN.Certificate.SharedKeys.v29135, maskMove23), (EN.Certificate.SharedKeys.v29201, maskMove24), (EN.Certificate.SharedKeys.v27457, maskMove42), (EN.Certificate.SharedKeys.v27548, maskMove43), (EN.Certificate.SharedKeys.v28476, maskMove44), (EN.Certificate.SharedKeys.v28531, maskMove45), (EN.Certificate.SharedKeys.v27776, maskMove46), (EN.Certificate.SharedKeys.v27861, maskMove47), (EN.Certificate.SharedKeys.v29135, maskMove48), (EN.Certificate.SharedKeys.v29201, maskMove49), (EN.Certificate.SharedKeys.v29676, maskMove25), (EN.Certificate.SharedKeys.v29698, maskMove26), (EN.Certificate.SharedKeys.v29752, maskMove27), (EN.Certificate.SharedKeys.v29818, maskMove28), (EN.Certificate.SharedKeys.v29752, maskMove29), (EN.Certificate.SharedKeys.v29818, maskMove30), (EN.Certificate.SharedKeys.v29857, maskMove31), (EN.Certificate.SharedKeys.v29903, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2300335) 67108864, #[(⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02563, maskMove50), (EN.Certificate.SharedKeys.v05496, maskMove51), (EN.Certificate.SharedKeys.v07630, maskMove52), (EN.Certificate.SharedKeys.v09618, maskMove53), (EN.Certificate.SharedKeys.v10416, maskMove54), (EN.Certificate.SharedKeys.v07716, maskMove55), (EN.Certificate.SharedKeys.v10417, maskMove56), (EN.Certificate.SharedKeys.v12835, maskMove57), (EN.Certificate.SharedKeys.v13627, maskMove58), (EN.Certificate.SharedKeys.v09861, maskMove59), (EN.Certificate.SharedKeys.v13033, maskMove60), (EN.Certificate.SharedKeys.v13462, maskMove61), (EN.Certificate.SharedKeys.v13830, maskMove62), (EN.Certificate.SharedKeys.v11121, maskMove63), (EN.Certificate.SharedKeys.v13832, maskMove64), (EN.Certificate.SharedKeys.v14726, maskMove65), (EN.Certificate.SharedKeys.v15048, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1868533) 67108864, #[(⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02564, maskMove50), (EN.Certificate.SharedKeys.v05495, maskMove67), (EN.Certificate.SharedKeys.v07630, maskMove52), (EN.Certificate.SharedKeys.v07714, maskMove68), (EN.Certificate.SharedKeys.v10416, maskMove54), (EN.Certificate.SharedKeys.v09617, maskMove69), (EN.Certificate.SharedKeys.v10417, maskMove56), (EN.Certificate.SharedKeys.v12834, maskMove70), (EN.Certificate.SharedKeys.v13627, maskMove58), (EN.Certificate.SharedKeys.v09858, maskMove71), (EN.Certificate.SharedKeys.v13033, maskMove60), (EN.Certificate.SharedKeys.v11118, maskMove72), (EN.Certificate.SharedKeys.v13830, maskMove62), (EN.Certificate.SharedKeys.v13464, maskMove73), (EN.Certificate.SharedKeys.v13832, maskMove64), (EN.Certificate.SharedKeys.v14723, maskMove74), (EN.Certificate.SharedKeys.v15048, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (27997) 33554432, #[(⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02561, maskMove50), (EN.Certificate.SharedKeys.v06338, maskMove75), (EN.Certificate.SharedKeys.v09617, maskMove69), (EN.Certificate.SharedKeys.v07716, maskMove55), (EN.Certificate.SharedKeys.v10417, maskMove56), (EN.Certificate.SharedKeys.v12520, maskMove76), (EN.Certificate.SharedKeys.v12834, maskMove70), (EN.Certificate.SharedKeys.v12835, maskMove57), (EN.Certificate.SharedKeys.v13627, maskMove58), (EN.Certificate.SharedKeys.v10378, maskMove77), (EN.Certificate.SharedKeys.v13464, maskMove73), (EN.Certificate.SharedKeys.v11121, maskMove63), (EN.Certificate.SharedKeys.v13832, maskMove64), (EN.Certificate.SharedKeys.v14652, maskMove78), (EN.Certificate.SharedKeys.v14723, maskMove74), (EN.Certificate.SharedKeys.v14726, maskMove65), (EN.Certificate.SharedKeys.v15048, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2628139) 67108864, #[(⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02562, maskMove50), (EN.Certificate.SharedKeys.v06337, maskMove79), (EN.Certificate.SharedKeys.v07714, maskMove68), (EN.Certificate.SharedKeys.v09618, maskMove53), (EN.Certificate.SharedKeys.v10416, maskMove54), (EN.Certificate.SharedKeys.v12520, maskMove76), (EN.Certificate.SharedKeys.v12834, maskMove70), (EN.Certificate.SharedKeys.v12835, maskMove57), (EN.Certificate.SharedKeys.v13627, maskMove58), (EN.Certificate.SharedKeys.v10376, maskMove80), (EN.Certificate.SharedKeys.v11118, maskMove72), (EN.Certificate.SharedKeys.v13462, maskMove61), (EN.Certificate.SharedKeys.v13830, maskMove62), (EN.Certificate.SharedKeys.v14652, maskMove78), (EN.Certificate.SharedKeys.v14723, maskMove74), (EN.Certificate.SharedKeys.v14726, maskMove65), (EN.Certificate.SharedKeys.v15048, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-235047) 33554432, #[(⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02560, maskMove50), (EN.Certificate.SharedKeys.v08299, maskMove81), (EN.Certificate.SharedKeys.v09858, maskMove71), (EN.Certificate.SharedKeys.v09861, maskMove59), (EN.Certificate.SharedKeys.v13033, maskMove60), (EN.Certificate.SharedKeys.v10376, maskMove80), (EN.Certificate.SharedKeys.v11118, maskMove72), (EN.Certificate.SharedKeys.v13462, maskMove61), (EN.Certificate.SharedKeys.v13830, maskMove62), (EN.Certificate.SharedKeys.v10378, maskMove77), (EN.Certificate.SharedKeys.v13464, maskMove73), (EN.Certificate.SharedKeys.v11121, maskMove63), (EN.Certificate.SharedKeys.v13832, maskMove64), (EN.Certificate.SharedKeys.v14652, maskMove78), (EN.Certificate.SharedKeys.v14723, maskMove74), (EN.Certificate.SharedKeys.v14726, maskMove65), (EN.Certificate.SharedKeys.v15048, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1689259) 67108864, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05496, maskMove67), (EN.Certificate.SharedKeys.v16347, maskMove82), (EN.Certificate.SharedKeys.v17135, maskMove83), (EN.Certificate.SharedKeys.v17166, maskMove84), (EN.Certificate.SharedKeys.v18736, maskMove85), (EN.Certificate.SharedKeys.v18252, maskMove86), (EN.Certificate.SharedKeys.v19143, maskMove87), (EN.Certificate.SharedKeys.v22357, maskMove88), (EN.Certificate.SharedKeys.v23010, maskMove89), (EN.Certificate.SharedKeys.v18307, maskMove90), (EN.Certificate.SharedKeys.v22396, maskMove91), (EN.Certificate.SharedKeys.v19266, maskMove92), (EN.Certificate.SharedKeys.v23076, maskMove93), (EN.Certificate.SharedKeys.v25695, maskMove94), (EN.Certificate.SharedKeys.v26216, maskMove95), (EN.Certificate.SharedKeys.v26327, maskMove96), (EN.Certificate.SharedKeys.v27130, maskMove97), (EN.Certificate.SharedKeys.v24562, maskMove98), (EN.Certificate.SharedKeys.v24931, maskMove99), (EN.Certificate.SharedKeys.v24986, maskMove100), (EN.Certificate.SharedKeys.v27336, maskMove101), (EN.Certificate.SharedKeys.v27555, maskMove102), (EN.Certificate.SharedKeys.v27868, maskMove103), (EN.Certificate.SharedKeys.v28599, maskMove104), (EN.Certificate.SharedKeys.v29281, maskMove105), (EN.Certificate.SharedKeys.v27645, maskMove106), (EN.Certificate.SharedKeys.v28720, maskMove107), (EN.Certificate.SharedKeys.v27976, maskMove108), (EN.Certificate.SharedKeys.v29425, maskMove109), (EN.Certificate.SharedKeys.v29765, maskMove110), (EN.Certificate.SharedKeys.v29950, maskMove111), (EN.Certificate.SharedKeys.v30031, maskMove112), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (496643) 67108864, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05495, maskMove67), (EN.Certificate.SharedKeys.v16912, maskMove114), (EN.Certificate.SharedKeys.v17135, maskMove83), (EN.Certificate.SharedKeys.v18633, maskMove115), (EN.Certificate.SharedKeys.v18736, maskMove85), (EN.Certificate.SharedKeys.v18986, maskMove116), (EN.Certificate.SharedKeys.v19143, maskMove87), (EN.Certificate.SharedKeys.v22916, maskMove117), (EN.Certificate.SharedKeys.v23010, maskMove89), (EN.Certificate.SharedKeys.v22226, maskMove118), (EN.Certificate.SharedKeys.v22396, maskMove91), (EN.Certificate.SharedKeys.v22955, maskMove119), (EN.Certificate.SharedKeys.v23076, maskMove93), (EN.Certificate.SharedKeys.v26106, maskMove120), (EN.Certificate.SharedKeys.v26216, maskMove95), (EN.Certificate.SharedKeys.v27052, maskMove121), (EN.Certificate.SharedKeys.v27130, maskMove97), (EN.Certificate.SharedKeys.v24869, maskMove122), (EN.Certificate.SharedKeys.v24931, maskMove99), (EN.Certificate.SharedKeys.v27302, maskMove123), (EN.Certificate.SharedKeys.v27336, maskMove101), (EN.Certificate.SharedKeys.v27782, maskMove124), (EN.Certificate.SharedKeys.v27868, maskMove103), (EN.Certificate.SharedKeys.v29203, maskMove125), (EN.Certificate.SharedKeys.v29281, maskMove105), (EN.Certificate.SharedKeys.v28654, maskMove126), (EN.Certificate.SharedKeys.v28720, maskMove107), (EN.Certificate.SharedKeys.v29347, maskMove127), (EN.Certificate.SharedKeys.v29425, maskMove109), (EN.Certificate.SharedKeys.v29904, maskMove128), (EN.Certificate.SharedKeys.v29950, maskMove111), (EN.Certificate.SharedKeys.v30117, maskMove129), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-143983) 33554432, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05494, maskMove67), (EN.Certificate.SharedKeys.v16933, maskMove130), (EN.Certificate.SharedKeys.v17166, maskMove84), (EN.Certificate.SharedKeys.v18633, maskMove115), (EN.Certificate.SharedKeys.v18736, maskMove85), (EN.Certificate.SharedKeys.v22181, maskMove131), (EN.Certificate.SharedKeys.v22357, maskMove88), (EN.Certificate.SharedKeys.v22916, maskMove117), (EN.Certificate.SharedKeys.v23010, maskMove89), (EN.Certificate.SharedKeys.v19107, maskMove132), (EN.Certificate.SharedKeys.v19266, maskMove92), (EN.Certificate.SharedKeys.v22955, maskMove119), (EN.Certificate.SharedKeys.v23076, maskMove93), (EN.Certificate.SharedKeys.v26282, maskMove133), (EN.Certificate.SharedKeys.v26327, maskMove96), (EN.Certificate.SharedKeys.v27052, maskMove121), (EN.Certificate.SharedKeys.v27130, maskMove97), (EN.Certificate.SharedKeys.v24886, maskMove134), (EN.Certificate.SharedKeys.v24986, maskMove100), (EN.Certificate.SharedKeys.v27302, maskMove123), (EN.Certificate.SharedKeys.v27336, maskMove101), (EN.Certificate.SharedKeys.v28533, maskMove135), (EN.Certificate.SharedKeys.v28599, maskMove104), (EN.Certificate.SharedKeys.v29203, maskMove125), (EN.Certificate.SharedKeys.v29281, maskMove105), (EN.Certificate.SharedKeys.v27934, maskMove136), (EN.Certificate.SharedKeys.v27976, maskMove108), (EN.Certificate.SharedKeys.v29347, maskMove127), (EN.Certificate.SharedKeys.v29425, maskMove109), (EN.Certificate.SharedKeys.v29988, maskMove137), (EN.Certificate.SharedKeys.v30031, maskMove112), (EN.Certificate.SharedKeys.v30117, maskMove129), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1504549) 67108864, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05493, maskMove67), (EN.Certificate.SharedKeys.v18027, maskMove138), (EN.Certificate.SharedKeys.v18252, maskMove86), (EN.Certificate.SharedKeys.v18986, maskMove116), (EN.Certificate.SharedKeys.v19143, maskMove87), (EN.Certificate.SharedKeys.v22181, maskMove131), (EN.Certificate.SharedKeys.v22357, maskMove88), (EN.Certificate.SharedKeys.v22916, maskMove117), (EN.Certificate.SharedKeys.v23010, maskMove89), (EN.Certificate.SharedKeys.v25647, maskMove139), (EN.Certificate.SharedKeys.v25695, maskMove94), (EN.Certificate.SharedKeys.v26106, maskMove120), (EN.Certificate.SharedKeys.v26216, maskMove95), (EN.Certificate.SharedKeys.v26282, maskMove133), (EN.Certificate.SharedKeys.v26327, maskMove96), (EN.Certificate.SharedKeys.v27052, maskMove121), (EN.Certificate.SharedKeys.v27130, maskMove97), (EN.Certificate.SharedKeys.v27465, maskMove140), (EN.Certificate.SharedKeys.v27555, maskMove102), (EN.Certificate.SharedKeys.v27782, maskMove124), (EN.Certificate.SharedKeys.v27868, maskMove103), (EN.Certificate.SharedKeys.v28533, maskMove135), (EN.Certificate.SharedKeys.v28599, maskMove104), (EN.Certificate.SharedKeys.v29203, maskMove125), (EN.Certificate.SharedKeys.v29281, maskMove105), (EN.Certificate.SharedKeys.v29699, maskMove141), (EN.Certificate.SharedKeys.v29765, maskMove110), (EN.Certificate.SharedKeys.v29904, maskMove128), (EN.Certificate.SharedKeys.v29950, maskMove111), (EN.Certificate.SharedKeys.v29988, maskMove137), (EN.Certificate.SharedKeys.v30031, maskMove112), (EN.Certificate.SharedKeys.v30117, maskMove129), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (681175) 67108864, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05492, maskMove67), (EN.Certificate.SharedKeys.v18091, maskMove142), (EN.Certificate.SharedKeys.v18307, maskMove90), (EN.Certificate.SharedKeys.v22226, maskMove118), (EN.Certificate.SharedKeys.v22396, maskMove91), (EN.Certificate.SharedKeys.v19107, maskMove132), (EN.Certificate.SharedKeys.v19266, maskMove92), (EN.Certificate.SharedKeys.v22955, maskMove119), (EN.Certificate.SharedKeys.v23076, maskMove93), (EN.Certificate.SharedKeys.v25647, maskMove139), (EN.Certificate.SharedKeys.v25695, maskMove94), (EN.Certificate.SharedKeys.v26106, maskMove120), (EN.Certificate.SharedKeys.v26216, maskMove95), (EN.Certificate.SharedKeys.v26282, maskMove133), (EN.Certificate.SharedKeys.v26327, maskMove96), (EN.Certificate.SharedKeys.v27052, maskMove121), (EN.Certificate.SharedKeys.v27130, maskMove97), (EN.Certificate.SharedKeys.v27610, maskMove143), (EN.Certificate.SharedKeys.v27645, maskMove106), (EN.Certificate.SharedKeys.v28654, maskMove126), (EN.Certificate.SharedKeys.v28720, maskMove107), (EN.Certificate.SharedKeys.v27934, maskMove136), (EN.Certificate.SharedKeys.v27976, maskMove108), (EN.Certificate.SharedKeys.v29347, maskMove127), (EN.Certificate.SharedKeys.v29425, maskMove109), (EN.Certificate.SharedKeys.v29699, maskMove141), (EN.Certificate.SharedKeys.v29765, maskMove110), (EN.Certificate.SharedKeys.v29904, maskMove128), (EN.Certificate.SharedKeys.v29950, maskMove111), (EN.Certificate.SharedKeys.v29988, maskMove137), (EN.Certificate.SharedKeys.v30031, maskMove112), (EN.Certificate.SharedKeys.v30117, maskMove129), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-70941) 16777216, #[(⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05491, maskMove67), (EN.Certificate.SharedKeys.v24480, maskMove144), (EN.Certificate.SharedKeys.v24562, maskMove98), (EN.Certificate.SharedKeys.v24869, maskMove122), (EN.Certificate.SharedKeys.v24931, maskMove99), (EN.Certificate.SharedKeys.v24886, maskMove134), (EN.Certificate.SharedKeys.v24986, maskMove100), (EN.Certificate.SharedKeys.v27302, maskMove123), (EN.Certificate.SharedKeys.v27336, maskMove101), (EN.Certificate.SharedKeys.v27465, maskMove140), (EN.Certificate.SharedKeys.v27555, maskMove102), (EN.Certificate.SharedKeys.v27782, maskMove124), (EN.Certificate.SharedKeys.v27868, maskMove103), (EN.Certificate.SharedKeys.v28533, maskMove135), (EN.Certificate.SharedKeys.v28599, maskMove104), (EN.Certificate.SharedKeys.v29203, maskMove125), (EN.Certificate.SharedKeys.v29281, maskMove105), (EN.Certificate.SharedKeys.v27610, maskMove143), (EN.Certificate.SharedKeys.v27645, maskMove106), (EN.Certificate.SharedKeys.v28654, maskMove126), (EN.Certificate.SharedKeys.v28720, maskMove107), (EN.Certificate.SharedKeys.v27934, maskMove136), (EN.Certificate.SharedKeys.v27976, maskMove108), (EN.Certificate.SharedKeys.v29347, maskMove127), (EN.Certificate.SharedKeys.v29425, maskMove109), (EN.Certificate.SharedKeys.v29699, maskMove141), (EN.Certificate.SharedKeys.v29765, maskMove110), (EN.Certificate.SharedKeys.v29904, maskMove128), (EN.Certificate.SharedKeys.v29950, maskMove111), (EN.Certificate.SharedKeys.v29988, maskMove137), (EN.Certificate.SharedKeys.v30031, maskMove112), (EN.Certificate.SharedKeys.v30117, maskMove129), (EN.Certificate.SharedKeys.v30208, maskMove113)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-426811) 16777216, #[(⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02585, maskMove50), (EN.Certificate.SharedKeys.v05503, maskMove67), (EN.Certificate.SharedKeys.v07636, maskMove52), (EN.Certificate.SharedKeys.v07729, maskMove68), (EN.Certificate.SharedKeys.v10431, maskMove54), (EN.Certificate.SharedKeys.v09623, maskMove69), (EN.Certificate.SharedKeys.v10444, maskMove56), (EN.Certificate.SharedKeys.v12842, maskMove70), (EN.Certificate.SharedKeys.v13641, maskMove58), (EN.Certificate.SharedKeys.v09868, maskMove71), (EN.Certificate.SharedKeys.v13046, maskMove60), (EN.Certificate.SharedKeys.v11134, maskMove72), (EN.Certificate.SharedKeys.v13852, maskMove62), (EN.Certificate.SharedKeys.v13482, maskMove73), (EN.Certificate.SharedKeys.v13857, maskMove64), (EN.Certificate.SharedKeys.v14740, maskMove74), (EN.Certificate.SharedKeys.v15055, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2625) 16777216, #[(⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02584, maskMove50), (EN.Certificate.SharedKeys.v05523, maskMove51), (EN.Certificate.SharedKeys.v07636, maskMove52), (EN.Certificate.SharedKeys.v09643, maskMove53), (EN.Certificate.SharedKeys.v10431, maskMove54), (EN.Certificate.SharedKeys.v07733, maskMove55), (EN.Certificate.SharedKeys.v10444, maskMove56), (EN.Certificate.SharedKeys.v12853, maskMove57), (EN.Certificate.SharedKeys.v13641, maskMove58), (EN.Certificate.SharedKeys.v09893, maskMove59), (EN.Certificate.SharedKeys.v13046, maskMove60), (EN.Certificate.SharedKeys.v13478, maskMove61), (EN.Certificate.SharedKeys.v13852, maskMove62), (EN.Certificate.SharedKeys.v11138, maskMove63), (EN.Certificate.SharedKeys.v13857, maskMove64), (EN.Certificate.SharedKeys.v14762, maskMove65), (EN.Certificate.SharedKeys.v15055, maskMove66)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-966145) 33554432, #[(⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02583, maskMove50), (EN.Certificate.SharedKeys.v06352, maskMove79), (EN.Certificate.SharedKeys.v07729, maskMove68), (EN.Certificate.SharedKeys.v09643, maskMove53), (EN.Certificate.SharedKeys.v10431, maskMove54), (EN.Certificate.SharedKeys.v12527, maskMove76), (EN.Certificate.SharedKeys.v12842, maskMove70), (EN.Certificate.SharedKeys.v12853, maskMove57), (EN.Certificate.SharedKeys.v13641, maskMove58), (EN.Certificate.SharedKeys.v10385, maskMove80), (EN.Certificate.SharedKeys.v11134, maskMove72), (EN.Certificate.SharedKeys.v13478, maskMove61), (EN.Certificate.SharedKeys.v13852, maskMove62), (EN.Certificate.SharedKeys.v14665, maskMove78), (EN.Certificate.SharedKeys.v14740, maskMove74), (EN.Certificate.SharedKeys.v14762, maskMove65), (EN.Certificate.SharedKeys.v15055, maskMove66)]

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

end EN.Certificate.ReplayDegreeRows.Rows05792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05808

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
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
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
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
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
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3028647) 67108864, #[(⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02582, maskMove0), (EN.Certificate.SharedKeys.v06232, maskMove1), (EN.Certificate.SharedKeys.v09623, maskMove2), (EN.Certificate.SharedKeys.v07733, maskMove3), (EN.Certificate.SharedKeys.v10444, maskMove4), (EN.Certificate.SharedKeys.v12527, maskMove5), (EN.Certificate.SharedKeys.v12842, maskMove6), (EN.Certificate.SharedKeys.v12853, maskMove7), (EN.Certificate.SharedKeys.v13641, maskMove8), (EN.Certificate.SharedKeys.v10296, maskMove9), (EN.Certificate.SharedKeys.v13482, maskMove10), (EN.Certificate.SharedKeys.v11138, maskMove11), (EN.Certificate.SharedKeys.v13857, maskMove12), (EN.Certificate.SharedKeys.v14665, maskMove13), (EN.Certificate.SharedKeys.v14740, maskMove14), (EN.Certificate.SharedKeys.v14762, maskMove15), (EN.Certificate.SharedKeys.v15055, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2404845) 67108864, #[(⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02581, maskMove0), (EN.Certificate.SharedKeys.v08306, maskMove17), (EN.Certificate.SharedKeys.v09868, maskMove18), (EN.Certificate.SharedKeys.v09893, maskMove19), (EN.Certificate.SharedKeys.v13046, maskMove20), (EN.Certificate.SharedKeys.v10385, maskMove21), (EN.Certificate.SharedKeys.v11134, maskMove22), (EN.Certificate.SharedKeys.v13478, maskMove23), (EN.Certificate.SharedKeys.v13852, maskMove24), (EN.Certificate.SharedKeys.v10296, maskMove9), (EN.Certificate.SharedKeys.v13482, maskMove10), (EN.Certificate.SharedKeys.v11138, maskMove11), (EN.Certificate.SharedKeys.v13857, maskMove12), (EN.Certificate.SharedKeys.v14665, maskMove13), (EN.Certificate.SharedKeys.v14740, maskMove14), (EN.Certificate.SharedKeys.v14762, maskMove15), (EN.Certificate.SharedKeys.v15055, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-891027) 67108864, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05503, maskMove25), (EN.Certificate.SharedKeys.v16348, maskMove26), (EN.Certificate.SharedKeys.v17136, maskMove27), (EN.Certificate.SharedKeys.v17168, maskMove28), (EN.Certificate.SharedKeys.v18738, maskMove29), (EN.Certificate.SharedKeys.v18253, maskMove30), (EN.Certificate.SharedKeys.v19144, maskMove31), (EN.Certificate.SharedKeys.v22358, maskMove32), (EN.Certificate.SharedKeys.v23012, maskMove33), (EN.Certificate.SharedKeys.v18308, maskMove34), (EN.Certificate.SharedKeys.v22398, maskMove35), (EN.Certificate.SharedKeys.v19268, maskMove36), (EN.Certificate.SharedKeys.v23079, maskMove37), (EN.Certificate.SharedKeys.v25696, maskMove38), (EN.Certificate.SharedKeys.v26218, maskMove39), (EN.Certificate.SharedKeys.v26329, maskMove40), (EN.Certificate.SharedKeys.v27131, maskMove41), (EN.Certificate.SharedKeys.v24564, maskMove42), (EN.Certificate.SharedKeys.v24933, maskMove43), (EN.Certificate.SharedKeys.v24990, maskMove44), (EN.Certificate.SharedKeys.v27338, maskMove45), (EN.Certificate.SharedKeys.v27557, maskMove46), (EN.Certificate.SharedKeys.v27870, maskMove47), (EN.Certificate.SharedKeys.v28600, maskMove48), (EN.Certificate.SharedKeys.v29282, maskMove49), (EN.Certificate.SharedKeys.v27647, maskMove50), (EN.Certificate.SharedKeys.v28722, maskMove51), (EN.Certificate.SharedKeys.v27978, maskMove52), (EN.Certificate.SharedKeys.v29427, maskMove53), (EN.Certificate.SharedKeys.v29766, maskMove54), (EN.Certificate.SharedKeys.v29951, maskMove55), (EN.Certificate.SharedKeys.v30033, maskMove56), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (95573) 33554432, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05502, maskMove25), (EN.Certificate.SharedKeys.v16913, maskMove58), (EN.Certificate.SharedKeys.v17136, maskMove27), (EN.Certificate.SharedKeys.v18634, maskMove59), (EN.Certificate.SharedKeys.v18738, maskMove29), (EN.Certificate.SharedKeys.v18987, maskMove60), (EN.Certificate.SharedKeys.v19144, maskMove31), (EN.Certificate.SharedKeys.v22917, maskMove61), (EN.Certificate.SharedKeys.v23012, maskMove33), (EN.Certificate.SharedKeys.v22228, maskMove62), (EN.Certificate.SharedKeys.v22398, maskMove35), (EN.Certificate.SharedKeys.v22957, maskMove63), (EN.Certificate.SharedKeys.v23079, maskMove37), (EN.Certificate.SharedKeys.v26107, maskMove64), (EN.Certificate.SharedKeys.v26218, maskMove39), (EN.Certificate.SharedKeys.v27053, maskMove65), (EN.Certificate.SharedKeys.v27131, maskMove41), (EN.Certificate.SharedKeys.v24870, maskMove66), (EN.Certificate.SharedKeys.v24933, maskMove43), (EN.Certificate.SharedKeys.v27303, maskMove67), (EN.Certificate.SharedKeys.v27338, maskMove45), (EN.Certificate.SharedKeys.v27783, maskMove68), (EN.Certificate.SharedKeys.v27870, maskMove47), (EN.Certificate.SharedKeys.v29204, maskMove69), (EN.Certificate.SharedKeys.v29282, maskMove49), (EN.Certificate.SharedKeys.v28656, maskMove70), (EN.Certificate.SharedKeys.v28722, maskMove51), (EN.Certificate.SharedKeys.v29349, maskMove71), (EN.Certificate.SharedKeys.v29427, maskMove53), (EN.Certificate.SharedKeys.v29905, maskMove72), (EN.Certificate.SharedKeys.v29951, maskMove55), (EN.Certificate.SharedKeys.v30118, maskMove73), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1830185) 33554432, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05501, maskMove25), (EN.Certificate.SharedKeys.v16935, maskMove74), (EN.Certificate.SharedKeys.v17168, maskMove28), (EN.Certificate.SharedKeys.v18634, maskMove59), (EN.Certificate.SharedKeys.v18738, maskMove29), (EN.Certificate.SharedKeys.v22182, maskMove75), (EN.Certificate.SharedKeys.v22358, maskMove32), (EN.Certificate.SharedKeys.v22917, maskMove61), (EN.Certificate.SharedKeys.v23012, maskMove33), (EN.Certificate.SharedKeys.v19108, maskMove76), (EN.Certificate.SharedKeys.v19268, maskMove36), (EN.Certificate.SharedKeys.v22957, maskMove63), (EN.Certificate.SharedKeys.v23079, maskMove37), (EN.Certificate.SharedKeys.v26284, maskMove77), (EN.Certificate.SharedKeys.v26329, maskMove40), (EN.Certificate.SharedKeys.v27053, maskMove65), (EN.Certificate.SharedKeys.v27131, maskMove41), (EN.Certificate.SharedKeys.v24889, maskMove78), (EN.Certificate.SharedKeys.v24990, maskMove44), (EN.Certificate.SharedKeys.v27303, maskMove67), (EN.Certificate.SharedKeys.v27338, maskMove45), (EN.Certificate.SharedKeys.v28534, maskMove79), (EN.Certificate.SharedKeys.v28600, maskMove48), (EN.Certificate.SharedKeys.v29204, maskMove69), (EN.Certificate.SharedKeys.v29282, maskMove49), (EN.Certificate.SharedKeys.v27936, maskMove80), (EN.Certificate.SharedKeys.v27978, maskMove52), (EN.Certificate.SharedKeys.v29349, maskMove71), (EN.Certificate.SharedKeys.v29427, maskMove53), (EN.Certificate.SharedKeys.v29990, maskMove81), (EN.Certificate.SharedKeys.v30033, maskMove56), (EN.Certificate.SharedKeys.v30118, maskMove73), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2447505) 67108864, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05500, maskMove25), (EN.Certificate.SharedKeys.v18020, maskMove82), (EN.Certificate.SharedKeys.v18253, maskMove30), (EN.Certificate.SharedKeys.v18987, maskMove60), (EN.Certificate.SharedKeys.v19144, maskMove31), (EN.Certificate.SharedKeys.v22182, maskMove75), (EN.Certificate.SharedKeys.v22358, maskMove32), (EN.Certificate.SharedKeys.v22917, maskMove61), (EN.Certificate.SharedKeys.v23012, maskMove33), (EN.Certificate.SharedKeys.v25642, maskMove83), (EN.Certificate.SharedKeys.v25696, maskMove38), (EN.Certificate.SharedKeys.v26107, maskMove64), (EN.Certificate.SharedKeys.v26218, maskMove39), (EN.Certificate.SharedKeys.v26284, maskMove77), (EN.Certificate.SharedKeys.v26329, maskMove40), (EN.Certificate.SharedKeys.v27053, maskMove65), (EN.Certificate.SharedKeys.v27131, maskMove41), (EN.Certificate.SharedKeys.v27466, maskMove84), (EN.Certificate.SharedKeys.v27557, maskMove46), (EN.Certificate.SharedKeys.v27783, maskMove68), (EN.Certificate.SharedKeys.v27870, maskMove47), (EN.Certificate.SharedKeys.v28534, maskMove79), (EN.Certificate.SharedKeys.v28600, maskMove48), (EN.Certificate.SharedKeys.v29204, maskMove69), (EN.Certificate.SharedKeys.v29282, maskMove49), (EN.Certificate.SharedKeys.v29700, maskMove85), (EN.Certificate.SharedKeys.v29766, maskMove54), (EN.Certificate.SharedKeys.v29905, maskMove72), (EN.Certificate.SharedKeys.v29951, maskMove55), (EN.Certificate.SharedKeys.v29990, maskMove81), (EN.Certificate.SharedKeys.v30033, maskMove56), (EN.Certificate.SharedKeys.v30118, maskMove73), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (52899) 67108864, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05499, maskMove25), (EN.Certificate.SharedKeys.v18092, maskMove86), (EN.Certificate.SharedKeys.v18308, maskMove34), (EN.Certificate.SharedKeys.v22228, maskMove62), (EN.Certificate.SharedKeys.v22398, maskMove35), (EN.Certificate.SharedKeys.v19108, maskMove76), (EN.Certificate.SharedKeys.v19268, maskMove36), (EN.Certificate.SharedKeys.v22957, maskMove63), (EN.Certificate.SharedKeys.v23079, maskMove37), (EN.Certificate.SharedKeys.v25642, maskMove83), (EN.Certificate.SharedKeys.v25696, maskMove38), (EN.Certificate.SharedKeys.v26107, maskMove64), (EN.Certificate.SharedKeys.v26218, maskMove39), (EN.Certificate.SharedKeys.v26284, maskMove77), (EN.Certificate.SharedKeys.v26329, maskMove40), (EN.Certificate.SharedKeys.v27053, maskMove65), (EN.Certificate.SharedKeys.v27131, maskMove41), (EN.Certificate.SharedKeys.v27612, maskMove87), (EN.Certificate.SharedKeys.v27647, maskMove50), (EN.Certificate.SharedKeys.v28656, maskMove70), (EN.Certificate.SharedKeys.v28722, maskMove51), (EN.Certificate.SharedKeys.v27936, maskMove80), (EN.Certificate.SharedKeys.v27978, maskMove52), (EN.Certificate.SharedKeys.v29349, maskMove71), (EN.Certificate.SharedKeys.v29427, maskMove53), (EN.Certificate.SharedKeys.v29700, maskMove85), (EN.Certificate.SharedKeys.v29766, maskMove54), (EN.Certificate.SharedKeys.v29905, maskMove72), (EN.Certificate.SharedKeys.v29951, maskMove55), (EN.Certificate.SharedKeys.v29990, maskMove81), (EN.Certificate.SharedKeys.v30033, maskMove56), (EN.Certificate.SharedKeys.v30118, maskMove73), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (3169) 67108864, #[(⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05498, maskMove25), (EN.Certificate.SharedKeys.v24482, maskMove88), (EN.Certificate.SharedKeys.v24564, maskMove42), (EN.Certificate.SharedKeys.v24870, maskMove66), (EN.Certificate.SharedKeys.v24933, maskMove43), (EN.Certificate.SharedKeys.v24889, maskMove78), (EN.Certificate.SharedKeys.v24990, maskMove44), (EN.Certificate.SharedKeys.v27303, maskMove67), (EN.Certificate.SharedKeys.v27338, maskMove45), (EN.Certificate.SharedKeys.v27466, maskMove84), (EN.Certificate.SharedKeys.v27557, maskMove46), (EN.Certificate.SharedKeys.v27783, maskMove68), (EN.Certificate.SharedKeys.v27870, maskMove47), (EN.Certificate.SharedKeys.v28534, maskMove79), (EN.Certificate.SharedKeys.v28600, maskMove48), (EN.Certificate.SharedKeys.v29204, maskMove69), (EN.Certificate.SharedKeys.v29282, maskMove49), (EN.Certificate.SharedKeys.v27612, maskMove87), (EN.Certificate.SharedKeys.v27647, maskMove50), (EN.Certificate.SharedKeys.v28656, maskMove70), (EN.Certificate.SharedKeys.v28722, maskMove51), (EN.Certificate.SharedKeys.v27936, maskMove80), (EN.Certificate.SharedKeys.v27978, maskMove52), (EN.Certificate.SharedKeys.v29349, maskMove71), (EN.Certificate.SharedKeys.v29427, maskMove53), (EN.Certificate.SharedKeys.v29700, maskMove85), (EN.Certificate.SharedKeys.v29766, maskMove54), (EN.Certificate.SharedKeys.v29905, maskMove72), (EN.Certificate.SharedKeys.v29951, maskMove55), (EN.Certificate.SharedKeys.v29990, maskMove81), (EN.Certificate.SharedKeys.v30033, maskMove56), (EN.Certificate.SharedKeys.v30118, maskMove73), (EN.Certificate.SharedKeys.v30209, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (840867) 67108864, #[(⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02606, maskMove0), (EN.Certificate.SharedKeys.v05510, maskMove25), (EN.Certificate.SharedKeys.v07643, maskMove89), (EN.Certificate.SharedKeys.v07722, maskMove90), (EN.Certificate.SharedKeys.v10438, maskMove91), (EN.Certificate.SharedKeys.v09637, maskMove2), (EN.Certificate.SharedKeys.v10458, maskMove4), (EN.Certificate.SharedKeys.v12848, maskMove6), (EN.Certificate.SharedKeys.v13648, maskMove8), (EN.Certificate.SharedKeys.v09812, maskMove18), (EN.Certificate.SharedKeys.v13040, maskMove20), (EN.Certificate.SharedKeys.v11088, maskMove22), (EN.Certificate.SharedKeys.v13845, maskMove24), (EN.Certificate.SharedKeys.v13509, maskMove10), (EN.Certificate.SharedKeys.v13885, maskMove12), (EN.Certificate.SharedKeys.v14733, maskMove14), (EN.Certificate.SharedKeys.v15062, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-13289) 16777216, #[(⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02605, maskMove0), (EN.Certificate.SharedKeys.v05530, maskMove92), (EN.Certificate.SharedKeys.v07643, maskMove89), (EN.Certificate.SharedKeys.v09650, maskMove93), (EN.Certificate.SharedKeys.v10438, maskMove91), (EN.Certificate.SharedKeys.v07746, maskMove3), (EN.Certificate.SharedKeys.v10458, maskMove4), (EN.Certificate.SharedKeys.v12859, maskMove7), (EN.Certificate.SharedKeys.v13648, maskMove8), (EN.Certificate.SharedKeys.v09879, maskMove19), (EN.Certificate.SharedKeys.v13040, maskMove20), (EN.Certificate.SharedKeys.v13471, maskMove23), (EN.Certificate.SharedKeys.v13845, maskMove24), (EN.Certificate.SharedKeys.v11159, maskMove11), (EN.Certificate.SharedKeys.v13885, maskMove12), (EN.Certificate.SharedKeys.v14776, maskMove15), (EN.Certificate.SharedKeys.v15062, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1159209) 67108864, #[(⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02604, maskMove0), (EN.Certificate.SharedKeys.v06345, maskMove94), (EN.Certificate.SharedKeys.v07722, maskMove90), (EN.Certificate.SharedKeys.v09650, maskMove93), (EN.Certificate.SharedKeys.v10438, maskMove91), (EN.Certificate.SharedKeys.v12534, maskMove5), (EN.Certificate.SharedKeys.v12848, maskMove6), (EN.Certificate.SharedKeys.v12859, maskMove7), (EN.Certificate.SharedKeys.v13648, maskMove8), (EN.Certificate.SharedKeys.v10364, maskMove21), (EN.Certificate.SharedKeys.v11088, maskMove22), (EN.Certificate.SharedKeys.v13471, maskMove23), (EN.Certificate.SharedKeys.v13845, maskMove24), (EN.Certificate.SharedKeys.v14658, maskMove95), (EN.Certificate.SharedKeys.v14733, maskMove14), (EN.Certificate.SharedKeys.v14776, maskMove15), (EN.Certificate.SharedKeys.v15062, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2602081) 67108864, #[(⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02603, maskMove0), (EN.Certificate.SharedKeys.v06358, maskMove1), (EN.Certificate.SharedKeys.v09637, maskMove2), (EN.Certificate.SharedKeys.v07746, maskMove3), (EN.Certificate.SharedKeys.v10458, maskMove4), (EN.Certificate.SharedKeys.v12534, maskMove5), (EN.Certificate.SharedKeys.v12848, maskMove6), (EN.Certificate.SharedKeys.v12859, maskMove7), (EN.Certificate.SharedKeys.v13648, maskMove8), (EN.Certificate.SharedKeys.v10389, maskMove9), (EN.Certificate.SharedKeys.v13509, maskMove10), (EN.Certificate.SharedKeys.v11159, maskMove11), (EN.Certificate.SharedKeys.v13885, maskMove12), (EN.Certificate.SharedKeys.v14658, maskMove95), (EN.Certificate.SharedKeys.v14733, maskMove14), (EN.Certificate.SharedKeys.v14776, maskMove15), (EN.Certificate.SharedKeys.v15062, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2664277) 67108864, #[(⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02602, maskMove0), (EN.Certificate.SharedKeys.v08251, maskMove17), (EN.Certificate.SharedKeys.v09812, maskMove18), (EN.Certificate.SharedKeys.v09879, maskMove19), (EN.Certificate.SharedKeys.v13040, maskMove20), (EN.Certificate.SharedKeys.v10364, maskMove21), (EN.Certificate.SharedKeys.v11088, maskMove22), (EN.Certificate.SharedKeys.v13471, maskMove23), (EN.Certificate.SharedKeys.v13845, maskMove24), (EN.Certificate.SharedKeys.v10389, maskMove9), (EN.Certificate.SharedKeys.v13509, maskMove10), (EN.Certificate.SharedKeys.v11159, maskMove11), (EN.Certificate.SharedKeys.v13885, maskMove12), (EN.Certificate.SharedKeys.v14658, maskMove95), (EN.Certificate.SharedKeys.v14733, maskMove14), (EN.Certificate.SharedKeys.v14776, maskMove15), (EN.Certificate.SharedKeys.v15062, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-181867) 67108864, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05510, maskMove25), (EN.Certificate.SharedKeys.v16349, maskMove26), (EN.Certificate.SharedKeys.v17137, maskMove27), (EN.Certificate.SharedKeys.v17167, maskMove28), (EN.Certificate.SharedKeys.v18739, maskMove29), (EN.Certificate.SharedKeys.v18255, maskMove30), (EN.Certificate.SharedKeys.v19146, maskMove31), (EN.Certificate.SharedKeys.v22359, maskMove32), (EN.Certificate.SharedKeys.v23013, maskMove33), (EN.Certificate.SharedKeys.v18299, maskMove34), (EN.Certificate.SharedKeys.v22397, maskMove35), (EN.Certificate.SharedKeys.v19260, maskMove36), (EN.Certificate.SharedKeys.v23078, maskMove37), (EN.Certificate.SharedKeys.v25698, maskMove38), (EN.Certificate.SharedKeys.v26219, maskMove39), (EN.Certificate.SharedKeys.v26328, maskMove40), (EN.Certificate.SharedKeys.v27132, maskMove41), (EN.Certificate.SharedKeys.v24565, maskMove42), (EN.Certificate.SharedKeys.v24935, maskMove43), (EN.Certificate.SharedKeys.v24989, maskMove44), (EN.Certificate.SharedKeys.v27340, maskMove45), (EN.Certificate.SharedKeys.v27559, maskMove46), (EN.Certificate.SharedKeys.v27872, maskMove47), (EN.Certificate.SharedKeys.v28601, maskMove48), (EN.Certificate.SharedKeys.v29283, maskMove49), (EN.Certificate.SharedKeys.v27646, maskMove50), (EN.Certificate.SharedKeys.v28721, maskMove51), (EN.Certificate.SharedKeys.v27977, maskMove52), (EN.Certificate.SharedKeys.v29426, maskMove53), (EN.Certificate.SharedKeys.v29767, maskMove54), (EN.Certificate.SharedKeys.v29952, maskMove55), (EN.Certificate.SharedKeys.v30032, maskMove56), (EN.Certificate.SharedKeys.v30210, maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (237233) 33554432, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05509, maskMove25), (EN.Certificate.SharedKeys.v16914, maskMove58), (EN.Certificate.SharedKeys.v17137, maskMove27), (EN.Certificate.SharedKeys.v18635, maskMove59), (EN.Certificate.SharedKeys.v18739, maskMove29), (EN.Certificate.SharedKeys.v18988, maskMove60), (EN.Certificate.SharedKeys.v19146, maskMove31), (EN.Certificate.SharedKeys.v22918, maskMove61), (EN.Certificate.SharedKeys.v23013, maskMove33), (EN.Certificate.SharedKeys.v22227, maskMove62), (EN.Certificate.SharedKeys.v22397, maskMove35), (EN.Certificate.SharedKeys.v22956, maskMove63), (EN.Certificate.SharedKeys.v23078, maskMove37), (EN.Certificate.SharedKeys.v26108, maskMove64), (EN.Certificate.SharedKeys.v26219, maskMove39), (EN.Certificate.SharedKeys.v27054, maskMove65), (EN.Certificate.SharedKeys.v27132, maskMove41), (EN.Certificate.SharedKeys.v24871, maskMove96), (EN.Certificate.SharedKeys.v24935, maskMove43), (EN.Certificate.SharedKeys.v27304, maskMove97), (EN.Certificate.SharedKeys.v27340, maskMove45), (EN.Certificate.SharedKeys.v27785, maskMove68), (EN.Certificate.SharedKeys.v27872, maskMove47), (EN.Certificate.SharedKeys.v29205, maskMove69), (EN.Certificate.SharedKeys.v29283, maskMove49), (EN.Certificate.SharedKeys.v28655, maskMove70), (EN.Certificate.SharedKeys.v28721, maskMove51), (EN.Certificate.SharedKeys.v29348, maskMove71), (EN.Certificate.SharedKeys.v29426, maskMove53), (EN.Certificate.SharedKeys.v29906, maskMove72), (EN.Certificate.SharedKeys.v29952, maskMove55), (EN.Certificate.SharedKeys.v30119, maskMove73), (EN.Certificate.SharedKeys.v30210, maskMove57)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1704211) 67108864, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05508, maskMove25), (EN.Certificate.SharedKeys.v16934, maskMove74), (EN.Certificate.SharedKeys.v17167, maskMove28), (EN.Certificate.SharedKeys.v18635, maskMove59), (EN.Certificate.SharedKeys.v18739, maskMove29), (EN.Certificate.SharedKeys.v22183, maskMove75), (EN.Certificate.SharedKeys.v22359, maskMove32), (EN.Certificate.SharedKeys.v22918, maskMove61), (EN.Certificate.SharedKeys.v23013, maskMove33), (EN.Certificate.SharedKeys.v19099, maskMove76), (EN.Certificate.SharedKeys.v19260, maskMove36), (EN.Certificate.SharedKeys.v22956, maskMove63), (EN.Certificate.SharedKeys.v23078, maskMove37), (EN.Certificate.SharedKeys.v26283, maskMove98), (EN.Certificate.SharedKeys.v26328, maskMove40), (EN.Certificate.SharedKeys.v27054, maskMove65), (EN.Certificate.SharedKeys.v27132, maskMove41), (EN.Certificate.SharedKeys.v24888, maskMove78), (EN.Certificate.SharedKeys.v24989, maskMove44), (EN.Certificate.SharedKeys.v27304, maskMove97), (EN.Certificate.SharedKeys.v27340, maskMove45), (EN.Certificate.SharedKeys.v28535, maskMove79), (EN.Certificate.SharedKeys.v28601, maskMove48), (EN.Certificate.SharedKeys.v29205, maskMove69), (EN.Certificate.SharedKeys.v29283, maskMove49), (EN.Certificate.SharedKeys.v27935, maskMove99), (EN.Certificate.SharedKeys.v27977, maskMove52), (EN.Certificate.SharedKeys.v29348, maskMove71), (EN.Certificate.SharedKeys.v29426, maskMove53), (EN.Certificate.SharedKeys.v29989, maskMove81), (EN.Certificate.SharedKeys.v30032, maskMove56), (EN.Certificate.SharedKeys.v30119, maskMove73), (EN.Certificate.SharedKeys.v30210, maskMove57)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05808
end
