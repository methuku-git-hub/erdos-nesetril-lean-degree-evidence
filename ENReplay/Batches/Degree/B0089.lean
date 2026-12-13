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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05696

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
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[1, 3, 0, 4, 2, 5, 6], #[2, 0, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[1, 4, 0, 6, 3, 2, 5], #[2, 0, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1184257) 16777216, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05424, maskMove0), (EN.Certificate.SharedKeys.v17977, maskMove1), (EN.Certificate.SharedKeys.v18219, maskMove2), (EN.Certificate.SharedKeys.v18964, maskMove3), (EN.Certificate.SharedKeys.v19101, maskMove4), (EN.Certificate.SharedKeys.v22147, maskMove5), (EN.Certificate.SharedKeys.v22329, maskMove6), (EN.Certificate.SharedKeys.v22887, maskMove7), (EN.Certificate.SharedKeys.v22967, maskMove8), (EN.Certificate.SharedKeys.v24633, maskMove9), (EN.Certificate.SharedKeys.v25671, maskMove10), (EN.Certificate.SharedKeys.v26063, maskMove11), (EN.Certificate.SharedKeys.v26173, maskMove12), (EN.Certificate.SharedKeys.v26071, maskMove13), (EN.Certificate.SharedKeys.v26181, maskMove14), (EN.Certificate.SharedKeys.v26985, maskMove15), (EN.Certificate.SharedKeys.v27023, maskMove16), (EN.Certificate.SharedKeys.v27445, maskMove17), (EN.Certificate.SharedKeys.v27520, maskMove18), (EN.Certificate.SharedKeys.v27758, maskMove19), (EN.Certificate.SharedKeys.v27824, maskMove20), (EN.Certificate.SharedKeys.v28435, maskMove21), (EN.Certificate.SharedKeys.v28490, maskMove22), (EN.Certificate.SharedKeys.v29084, maskMove23), (EN.Certificate.SharedKeys.v29150, maskMove24), (EN.Certificate.SharedKeys.v29662, maskMove25), (EN.Certificate.SharedKeys.v29684, maskMove26), (EN.Certificate.SharedKeys.v29735, maskMove27), (EN.Certificate.SharedKeys.v29801, maskMove28), (EN.Certificate.SharedKeys.v29740, maskMove29), (EN.Certificate.SharedKeys.v29806, maskMove30), (EN.Certificate.SharedKeys.v29847, maskMove31), (EN.Certificate.SharedKeys.v29893, maskMove32)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-331059) 2097152, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05423, maskMove0), (EN.Certificate.SharedKeys.v17980, maskMove33), (EN.Certificate.SharedKeys.v18226, maskMove34), (EN.Certificate.SharedKeys.v22154, maskMove35), (EN.Certificate.SharedKeys.v22336, maskMove36), (EN.Certificate.SharedKeys.v18969, maskMove37), (EN.Certificate.SharedKeys.v19116, maskMove38), (EN.Certificate.SharedKeys.v22893, maskMove39), (EN.Certificate.SharedKeys.v22975, maskMove40), (EN.Certificate.SharedKeys.v24633, maskMove9), (EN.Certificate.SharedKeys.v25671, maskMove10), (EN.Certificate.SharedKeys.v26063, maskMove11), (EN.Certificate.SharedKeys.v26173, maskMove12), (EN.Certificate.SharedKeys.v26071, maskMove13), (EN.Certificate.SharedKeys.v26181, maskMove14), (EN.Certificate.SharedKeys.v26985, maskMove15), (EN.Certificate.SharedKeys.v27023, maskMove16), (EN.Certificate.SharedKeys.v27450, maskMove41), (EN.Certificate.SharedKeys.v27528, maskMove42), (EN.Certificate.SharedKeys.v28443, maskMove43), (EN.Certificate.SharedKeys.v28498, maskMove44), (EN.Certificate.SharedKeys.v27767, maskMove45), (EN.Certificate.SharedKeys.v27833, maskMove46), (EN.Certificate.SharedKeys.v29093, maskMove47), (EN.Certificate.SharedKeys.v29159, maskMove48), (EN.Certificate.SharedKeys.v29662, maskMove25), (EN.Certificate.SharedKeys.v29684, maskMove26), (EN.Certificate.SharedKeys.v29735, maskMove27), (EN.Certificate.SharedKeys.v29801, maskMove28), (EN.Certificate.SharedKeys.v29740, maskMove29), (EN.Certificate.SharedKeys.v29806, maskMove30), (EN.Certificate.SharedKeys.v29847, maskMove31), (EN.Certificate.SharedKeys.v29893, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (428111) 33554432, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05422, maskMove0), (EN.Certificate.SharedKeys.v24463, maskMove49), (EN.Certificate.SharedKeys.v24545, maskMove50), (EN.Certificate.SharedKeys.v24857, maskMove51), (EN.Certificate.SharedKeys.v24896, maskMove52), (EN.Certificate.SharedKeys.v24858, maskMove53), (EN.Certificate.SharedKeys.v24904, maskMove54), (EN.Certificate.SharedKeys.v27291, maskMove55), (EN.Certificate.SharedKeys.v27311, maskMove56), (EN.Certificate.SharedKeys.v27445, maskMove17), (EN.Certificate.SharedKeys.v27520, maskMove18), (EN.Certificate.SharedKeys.v27758, maskMove19), (EN.Certificate.SharedKeys.v27824, maskMove20), (EN.Certificate.SharedKeys.v28435, maskMove21), (EN.Certificate.SharedKeys.v28490, maskMove22), (EN.Certificate.SharedKeys.v29084, maskMove23), (EN.Certificate.SharedKeys.v29150, maskMove24), (EN.Certificate.SharedKeys.v27450, maskMove41), (EN.Certificate.SharedKeys.v27528, maskMove42), (EN.Certificate.SharedKeys.v28443, maskMove43), (EN.Certificate.SharedKeys.v28498, maskMove44), (EN.Certificate.SharedKeys.v27767, maskMove45), (EN.Certificate.SharedKeys.v27833, maskMove46), (EN.Certificate.SharedKeys.v29093, maskMove47), (EN.Certificate.SharedKeys.v29159, maskMove48), (EN.Certificate.SharedKeys.v29662, maskMove25), (EN.Certificate.SharedKeys.v29684, maskMove26), (EN.Certificate.SharedKeys.v29735, maskMove27), (EN.Certificate.SharedKeys.v29801, maskMove28), (EN.Certificate.SharedKeys.v29740, maskMove29), (EN.Certificate.SharedKeys.v29806, maskMove30), (EN.Certificate.SharedKeys.v29847, maskMove31), (EN.Certificate.SharedKeys.v29893, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1067345) 8388608, #[(⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02550, maskMove57), (EN.Certificate.SharedKeys.v05434, maskMove58), (EN.Certificate.SharedKeys.v07580, maskMove59), (EN.Certificate.SharedKeys.v09533, maskMove60), (EN.Certificate.SharedKeys.v10324, maskMove61), (EN.Certificate.SharedKeys.v07586, maskMove62), (EN.Certificate.SharedKeys.v10325, maskMove63), (EN.Certificate.SharedKeys.v12772, maskMove64), (EN.Certificate.SharedKeys.v13537, maskMove65), (EN.Certificate.SharedKeys.v09566, maskMove66), (EN.Certificate.SharedKeys.v12805, maskMove67), (EN.Certificate.SharedKeys.v12776, maskMove68), (EN.Certificate.SharedKeys.v13540, maskMove69), (EN.Certificate.SharedKeys.v10338, maskMove70), (EN.Certificate.SharedKeys.v13543, maskMove71), (EN.Certificate.SharedKeys.v13595, maskMove72), (EN.Certificate.SharedKeys.v14647, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-510021) 67108864, #[(⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02551, maskMove57), (EN.Certificate.SharedKeys.v05433, maskMove0), (EN.Certificate.SharedKeys.v07580, maskMove59), (EN.Certificate.SharedKeys.v07584, maskMove74), (EN.Certificate.SharedKeys.v10324, maskMove61), (EN.Certificate.SharedKeys.v09531, maskMove75), (EN.Certificate.SharedKeys.v10325, maskMove63), (EN.Certificate.SharedKeys.v12771, maskMove76), (EN.Certificate.SharedKeys.v13537, maskMove65), (EN.Certificate.SharedKeys.v09563, maskMove77), (EN.Certificate.SharedKeys.v12805, maskMove67), (EN.Certificate.SharedKeys.v10335, maskMove78), (EN.Certificate.SharedKeys.v13540, maskMove69), (EN.Certificate.SharedKeys.v12778, maskMove79), (EN.Certificate.SharedKeys.v13543, maskMove71), (EN.Certificate.SharedKeys.v13593, maskMove80), (EN.Certificate.SharedKeys.v14647, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (324511) 8388608, #[(⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02548, maskMove57), (EN.Certificate.SharedKeys.v05440, maskMove81), (EN.Certificate.SharedKeys.v09531, maskMove75), (EN.Certificate.SharedKeys.v07586, maskMove62), (EN.Certificate.SharedKeys.v10325, maskMove63), (EN.Certificate.SharedKeys.v09550, maskMove82), (EN.Certificate.SharedKeys.v12771, maskMove76), (EN.Certificate.SharedKeys.v12772, maskMove64), (EN.Certificate.SharedKeys.v13537, maskMove65), (EN.Certificate.SharedKeys.v07620, maskMove83), (EN.Certificate.SharedKeys.v12778, maskMove79), (EN.Certificate.SharedKeys.v10338, maskMove70), (EN.Certificate.SharedKeys.v13543, maskMove71), (EN.Certificate.SharedKeys.v10407, maskMove84), (EN.Certificate.SharedKeys.v13593, maskMove80), (EN.Certificate.SharedKeys.v13595, maskMove72), (EN.Certificate.SharedKeys.v14647, maskMove73)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2273945) 33554432, #[(⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02549, maskMove57), (EN.Certificate.SharedKeys.v05438, maskMove85), (EN.Certificate.SharedKeys.v07584, maskMove74), (EN.Certificate.SharedKeys.v09533, maskMove60), (EN.Certificate.SharedKeys.v10324, maskMove61), (EN.Certificate.SharedKeys.v09550, maskMove82), (EN.Certificate.SharedKeys.v12771, maskMove76), (EN.Certificate.SharedKeys.v12772, maskMove64), (EN.Certificate.SharedKeys.v13537, maskMove65), (EN.Certificate.SharedKeys.v07618, maskMove86), (EN.Certificate.SharedKeys.v10335, maskMove78), (EN.Certificate.SharedKeys.v12776, maskMove68), (EN.Certificate.SharedKeys.v13540, maskMove69), (EN.Certificate.SharedKeys.v10407, maskMove84), (EN.Certificate.SharedKeys.v13593, maskMove80), (EN.Certificate.SharedKeys.v13595, maskMove72), (EN.Certificate.SharedKeys.v14647, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (3803257) 33554432, #[(⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02547, maskMove57), (EN.Certificate.SharedKeys.v05487, maskMove87), (EN.Certificate.SharedKeys.v09563, maskMove77), (EN.Certificate.SharedKeys.v09566, maskMove66), (EN.Certificate.SharedKeys.v12805, maskMove67), (EN.Certificate.SharedKeys.v07618, maskMove86), (EN.Certificate.SharedKeys.v10335, maskMove78), (EN.Certificate.SharedKeys.v12776, maskMove68), (EN.Certificate.SharedKeys.v13540, maskMove69), (EN.Certificate.SharedKeys.v07620, maskMove83), (EN.Certificate.SharedKeys.v12778, maskMove79), (EN.Certificate.SharedKeys.v10338, maskMove70), (EN.Certificate.SharedKeys.v13543, maskMove71), (EN.Certificate.SharedKeys.v10407, maskMove84), (EN.Certificate.SharedKeys.v13593, maskMove80), (EN.Certificate.SharedKeys.v13595, maskMove72), (EN.Certificate.SharedKeys.v14647, maskMove73)]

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
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (785499) 33554432, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05434, maskMove0), (EN.Certificate.SharedKeys.v16336, maskMove88), (EN.Certificate.SharedKeys.v17114, maskMove89), (EN.Certificate.SharedKeys.v17120, maskMove90), (EN.Certificate.SharedKeys.v18718, maskMove91), (EN.Certificate.SharedKeys.v18222, maskMove2), (EN.Certificate.SharedKeys.v19103, maskMove4), (EN.Certificate.SharedKeys.v22330, maskMove6), (EN.Certificate.SharedKeys.v22969, maskMove8), (EN.Certificate.SharedKeys.v18229, maskMove34), (EN.Certificate.SharedKeys.v22337, maskMove36), (EN.Certificate.SharedKeys.v19118, maskMove38), (EN.Certificate.SharedKeys.v22977, maskMove40), (EN.Certificate.SharedKeys.v25675, maskMove10), (EN.Certificate.SharedKeys.v26175, maskMove12), (EN.Certificate.SharedKeys.v26183, maskMove14), (EN.Certificate.SharedKeys.v27028, maskMove16), (EN.Certificate.SharedKeys.v24551, maskMove50), (EN.Certificate.SharedKeys.v24899, maskMove52), (EN.Certificate.SharedKeys.v24912, maskMove54), (EN.Certificate.SharedKeys.v27315, maskMove56), (EN.Certificate.SharedKeys.v27522, maskMove18), (EN.Certificate.SharedKeys.v27827, maskMove20), (EN.Certificate.SharedKeys.v28494, maskMove22), (EN.Certificate.SharedKeys.v29155, maskMove24), (EN.Certificate.SharedKeys.v27535, maskMove42), (EN.Certificate.SharedKeys.v28502, maskMove44), (EN.Certificate.SharedKeys.v27842, maskMove46), (EN.Certificate.SharedKeys.v29164, maskMove48), (EN.Certificate.SharedKeys.v29688, maskMove26), (EN.Certificate.SharedKeys.v29802, maskMove28), (EN.Certificate.SharedKeys.v29807, maskMove30), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1272795) 16777216, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05433, maskMove0), (EN.Certificate.SharedKeys.v16899, maskMove92), (EN.Certificate.SharedKeys.v17114, maskMove89), (EN.Certificate.SharedKeys.v18615, maskMove93), (EN.Certificate.SharedKeys.v18718, maskMove91), (EN.Certificate.SharedKeys.v18965, maskMove3), (EN.Certificate.SharedKeys.v19103, maskMove4), (EN.Certificate.SharedKeys.v22888, maskMove7), (EN.Certificate.SharedKeys.v22969, maskMove8), (EN.Certificate.SharedKeys.v22155, maskMove35), (EN.Certificate.SharedKeys.v22337, maskMove36), (EN.Certificate.SharedKeys.v22894, maskMove39), (EN.Certificate.SharedKeys.v22977, maskMove40), (EN.Certificate.SharedKeys.v26065, maskMove11), (EN.Certificate.SharedKeys.v26175, maskMove12), (EN.Certificate.SharedKeys.v26990, maskMove15), (EN.Certificate.SharedKeys.v27028, maskMove16), (EN.Certificate.SharedKeys.v24860, maskMove94), (EN.Certificate.SharedKeys.v24899, maskMove52), (EN.Certificate.SharedKeys.v27293, maskMove95), (EN.Certificate.SharedKeys.v27315, maskMove56), (EN.Certificate.SharedKeys.v27761, maskMove19), (EN.Certificate.SharedKeys.v27827, maskMove20), (EN.Certificate.SharedKeys.v29089, maskMove23), (EN.Certificate.SharedKeys.v29155, maskMove24), (EN.Certificate.SharedKeys.v28447, maskMove43), (EN.Certificate.SharedKeys.v28502, maskMove44), (EN.Certificate.SharedKeys.v29098, maskMove47), (EN.Certificate.SharedKeys.v29164, maskMove48), (EN.Certificate.SharedKeys.v29736, maskMove27), (EN.Certificate.SharedKeys.v29802, maskMove28), (EN.Certificate.SharedKeys.v29848, maskMove31), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1088681) 33554432, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05432, maskMove0), (EN.Certificate.SharedKeys.v16900, maskMove96), (EN.Certificate.SharedKeys.v17120, maskMove90), (EN.Certificate.SharedKeys.v18615, maskMove93), (EN.Certificate.SharedKeys.v18718, maskMove91), (EN.Certificate.SharedKeys.v22148, maskMove5), (EN.Certificate.SharedKeys.v22330, maskMove6), (EN.Certificate.SharedKeys.v22888, maskMove7), (EN.Certificate.SharedKeys.v22969, maskMove8), (EN.Certificate.SharedKeys.v18970, maskMove37), (EN.Certificate.SharedKeys.v19118, maskMove38), (EN.Certificate.SharedKeys.v22894, maskMove39), (EN.Certificate.SharedKeys.v22977, maskMove40), (EN.Certificate.SharedKeys.v26073, maskMove13), (EN.Certificate.SharedKeys.v26183, maskMove14), (EN.Certificate.SharedKeys.v26990, maskMove15), (EN.Certificate.SharedKeys.v27028, maskMove16), (EN.Certificate.SharedKeys.v24861, maskMove97), (EN.Certificate.SharedKeys.v24912, maskMove54), (EN.Certificate.SharedKeys.v27293, maskMove95), (EN.Certificate.SharedKeys.v27315, maskMove56), (EN.Certificate.SharedKeys.v28439, maskMove21), (EN.Certificate.SharedKeys.v28494, maskMove22), (EN.Certificate.SharedKeys.v29089, maskMove23), (EN.Certificate.SharedKeys.v29155, maskMove24), (EN.Certificate.SharedKeys.v27769, maskMove98), (EN.Certificate.SharedKeys.v27842, maskMove46), (EN.Certificate.SharedKeys.v29098, maskMove47), (EN.Certificate.SharedKeys.v29164, maskMove48), (EN.Certificate.SharedKeys.v29741, maskMove29), (EN.Certificate.SharedKeys.v29807, maskMove30), (EN.Certificate.SharedKeys.v29848, maskMove31), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1787225) 8388608, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05431, maskMove0), (EN.Certificate.SharedKeys.v17978, maskMove1), (EN.Certificate.SharedKeys.v18222, maskMove2), (EN.Certificate.SharedKeys.v18965, maskMove3), (EN.Certificate.SharedKeys.v19103, maskMove4), (EN.Certificate.SharedKeys.v22148, maskMove5), (EN.Certificate.SharedKeys.v22330, maskMove6), (EN.Certificate.SharedKeys.v22888, maskMove7), (EN.Certificate.SharedKeys.v22969, maskMove8), (EN.Certificate.SharedKeys.v24634, maskMove9), (EN.Certificate.SharedKeys.v25675, maskMove10), (EN.Certificate.SharedKeys.v26065, maskMove11), (EN.Certificate.SharedKeys.v26175, maskMove12), (EN.Certificate.SharedKeys.v26073, maskMove13), (EN.Certificate.SharedKeys.v26183, maskMove14), (EN.Certificate.SharedKeys.v26990, maskMove15), (EN.Certificate.SharedKeys.v27028, maskMove16), (EN.Certificate.SharedKeys.v27447, maskMove17), (EN.Certificate.SharedKeys.v27522, maskMove18), (EN.Certificate.SharedKeys.v27761, maskMove19), (EN.Certificate.SharedKeys.v27827, maskMove20), (EN.Certificate.SharedKeys.v28439, maskMove21), (EN.Certificate.SharedKeys.v28494, maskMove22), (EN.Certificate.SharedKeys.v29089, maskMove23), (EN.Certificate.SharedKeys.v29155, maskMove24), (EN.Certificate.SharedKeys.v29666, maskMove25), (EN.Certificate.SharedKeys.v29688, maskMove26), (EN.Certificate.SharedKeys.v29736, maskMove27), (EN.Certificate.SharedKeys.v29802, maskMove28), (EN.Certificate.SharedKeys.v29741, maskMove29), (EN.Certificate.SharedKeys.v29807, maskMove30), (EN.Certificate.SharedKeys.v29848, maskMove31), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5352999) 33554432, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05430, maskMove0), (EN.Certificate.SharedKeys.v17983, maskMove33), (EN.Certificate.SharedKeys.v18229, maskMove34), (EN.Certificate.SharedKeys.v22155, maskMove35), (EN.Certificate.SharedKeys.v22337, maskMove36), (EN.Certificate.SharedKeys.v18970, maskMove37), (EN.Certificate.SharedKeys.v19118, maskMove38), (EN.Certificate.SharedKeys.v22894, maskMove39), (EN.Certificate.SharedKeys.v22977, maskMove40), (EN.Certificate.SharedKeys.v24634, maskMove9), (EN.Certificate.SharedKeys.v25675, maskMove10), (EN.Certificate.SharedKeys.v26065, maskMove11), (EN.Certificate.SharedKeys.v26175, maskMove12), (EN.Certificate.SharedKeys.v26073, maskMove13), (EN.Certificate.SharedKeys.v26183, maskMove14), (EN.Certificate.SharedKeys.v26990, maskMove15), (EN.Certificate.SharedKeys.v27028, maskMove16), (EN.Certificate.SharedKeys.v27457, maskMove41), (EN.Certificate.SharedKeys.v27535, maskMove42), (EN.Certificate.SharedKeys.v28447, maskMove43), (EN.Certificate.SharedKeys.v28502, maskMove44), (EN.Certificate.SharedKeys.v27769, maskMove98), (EN.Certificate.SharedKeys.v27842, maskMove46), (EN.Certificate.SharedKeys.v29098, maskMove47), (EN.Certificate.SharedKeys.v29164, maskMove48), (EN.Certificate.SharedKeys.v29666, maskMove25), (EN.Certificate.SharedKeys.v29688, maskMove26), (EN.Certificate.SharedKeys.v29736, maskMove27), (EN.Certificate.SharedKeys.v29802, maskMove28), (EN.Certificate.SharedKeys.v29741, maskMove29), (EN.Certificate.SharedKeys.v29807, maskMove30), (EN.Certificate.SharedKeys.v29848, maskMove31), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (4311773) 67108864, #[(⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05429, maskMove0), (EN.Certificate.SharedKeys.v24469, maskMove49), (EN.Certificate.SharedKeys.v24551, maskMove50), (EN.Certificate.SharedKeys.v24860, maskMove94), (EN.Certificate.SharedKeys.v24899, maskMove52), (EN.Certificate.SharedKeys.v24861, maskMove97), (EN.Certificate.SharedKeys.v24912, maskMove54), (EN.Certificate.SharedKeys.v27293, maskMove95), (EN.Certificate.SharedKeys.v27315, maskMove56), (EN.Certificate.SharedKeys.v27447, maskMove17), (EN.Certificate.SharedKeys.v27522, maskMove18), (EN.Certificate.SharedKeys.v27761, maskMove19), (EN.Certificate.SharedKeys.v27827, maskMove20), (EN.Certificate.SharedKeys.v28439, maskMove21), (EN.Certificate.SharedKeys.v28494, maskMove22), (EN.Certificate.SharedKeys.v29089, maskMove23), (EN.Certificate.SharedKeys.v29155, maskMove24), (EN.Certificate.SharedKeys.v27457, maskMove41), (EN.Certificate.SharedKeys.v27535, maskMove42), (EN.Certificate.SharedKeys.v28447, maskMove43), (EN.Certificate.SharedKeys.v28502, maskMove44), (EN.Certificate.SharedKeys.v27769, maskMove98), (EN.Certificate.SharedKeys.v27842, maskMove46), (EN.Certificate.SharedKeys.v29098, maskMove47), (EN.Certificate.SharedKeys.v29164, maskMove48), (EN.Certificate.SharedKeys.v29666, maskMove25), (EN.Certificate.SharedKeys.v29688, maskMove26), (EN.Certificate.SharedKeys.v29736, maskMove27), (EN.Certificate.SharedKeys.v29802, maskMove28), (EN.Certificate.SharedKeys.v29741, maskMove29), (EN.Certificate.SharedKeys.v29807, maskMove30), (EN.Certificate.SharedKeys.v29848, maskMove31), (EN.Certificate.SharedKeys.v29894, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3568957) 67108864, #[(⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02544, maskMove57), (EN.Certificate.SharedKeys.v05441, maskMove81), (EN.Certificate.SharedKeys.v09532, maskMove75), (EN.Certificate.SharedKeys.v07587, maskMove62), (EN.Certificate.SharedKeys.v10323, maskMove63), (EN.Certificate.SharedKeys.v09552, maskMove82), (EN.Certificate.SharedKeys.v12769, maskMove76), (EN.Certificate.SharedKeys.v12770, maskMove64), (EN.Certificate.SharedKeys.v13535, maskMove65), (EN.Certificate.SharedKeys.v07622, maskMove83), (EN.Certificate.SharedKeys.v12779, maskMove79), (EN.Certificate.SharedKeys.v10339, maskMove70), (EN.Certificate.SharedKeys.v13544, maskMove71), (EN.Certificate.SharedKeys.v10409, maskMove84), (EN.Certificate.SharedKeys.v13594, maskMove80), (EN.Certificate.SharedKeys.v13598, maskMove72), (EN.Certificate.SharedKeys.v14646, maskMove73)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (7059553) 67108864, #[(⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02548, maskMove57), (EN.Certificate.SharedKeys.v05432, maskMove58), (EN.Certificate.SharedKeys.v07579, maskMove59), (EN.Certificate.SharedKeys.v09530, maskMove60), (EN.Certificate.SharedKeys.v10321, maskMove61), (EN.Certificate.SharedKeys.v07587, maskMove62), (EN.Certificate.SharedKeys.v10323, maskMove63), (EN.Certificate.SharedKeys.v12770, maskMove64), (EN.Certificate.SharedKeys.v13535, maskMove65), (EN.Certificate.SharedKeys.v09564, maskMove66), (EN.Certificate.SharedKeys.v12803, maskMove67), (EN.Certificate.SharedKeys.v12774, maskMove68), (EN.Certificate.SharedKeys.v13539, maskMove69), (EN.Certificate.SharedKeys.v10339, maskMove70), (EN.Certificate.SharedKeys.v13544, maskMove71), (EN.Certificate.SharedKeys.v13598, maskMove72), (EN.Certificate.SharedKeys.v14646, maskMove73)]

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

end EN.Certificate.ReplayDegreeRows.Rows05696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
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
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[3, 6, 1, 4, 0, 2, 5], #[4, 2, 5, 0, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[5, 3, 2, 1, 0, 4], #[4, 3, 2, 1, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[4, 5, 1, 3, 0, 2], #[4, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (2681275) 33554432, #[(⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02543, maskMove0), (EN.Certificate.SharedKeys.v05488, maskMove1), (EN.Certificate.SharedKeys.v09562, maskMove2), (EN.Certificate.SharedKeys.v09564, maskMove3), (EN.Certificate.SharedKeys.v12803, maskMove4), (EN.Certificate.SharedKeys.v07619, maskMove5), (EN.Certificate.SharedKeys.v10334, maskMove6), (EN.Certificate.SharedKeys.v12774, maskMove7), (EN.Certificate.SharedKeys.v13539, maskMove8), (EN.Certificate.SharedKeys.v07622, maskMove9), (EN.Certificate.SharedKeys.v12779, maskMove10), (EN.Certificate.SharedKeys.v10339, maskMove11), (EN.Certificate.SharedKeys.v13544, maskMove12), (EN.Certificate.SharedKeys.v10409, maskMove13), (EN.Certificate.SharedKeys.v13594, maskMove14), (EN.Certificate.SharedKeys.v13598, maskMove15), (EN.Certificate.SharedKeys.v14646, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1413209) 8388608, #[(⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02549, maskMove17), (EN.Certificate.SharedKeys.v05431, maskMove18), (EN.Certificate.SharedKeys.v07579, maskMove19), (EN.Certificate.SharedKeys.v07583, maskMove20), (EN.Certificate.SharedKeys.v10321, maskMove21), (EN.Certificate.SharedKeys.v09532, maskMove22), (EN.Certificate.SharedKeys.v10323, maskMove23), (EN.Certificate.SharedKeys.v12769, maskMove24), (EN.Certificate.SharedKeys.v13535, maskMove25), (EN.Certificate.SharedKeys.v09562, maskMove2), (EN.Certificate.SharedKeys.v12803, maskMove4), (EN.Certificate.SharedKeys.v10334, maskMove6), (EN.Certificate.SharedKeys.v13539, maskMove8), (EN.Certificate.SharedKeys.v12779, maskMove10), (EN.Certificate.SharedKeys.v13544, maskMove12), (EN.Certificate.SharedKeys.v13594, maskMove14), (EN.Certificate.SharedKeys.v14646, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1155719) 33554432, #[(⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02545, maskMove0), (EN.Certificate.SharedKeys.v05437, maskMove26), (EN.Certificate.SharedKeys.v07583, maskMove20), (EN.Certificate.SharedKeys.v09530, maskMove27), (EN.Certificate.SharedKeys.v10321, maskMove21), (EN.Certificate.SharedKeys.v09552, maskMove28), (EN.Certificate.SharedKeys.v12769, maskMove24), (EN.Certificate.SharedKeys.v12770, maskMove29), (EN.Certificate.SharedKeys.v13535, maskMove25), (EN.Certificate.SharedKeys.v07619, maskMove5), (EN.Certificate.SharedKeys.v10334, maskMove6), (EN.Certificate.SharedKeys.v12774, maskMove7), (EN.Certificate.SharedKeys.v13539, maskMove8), (EN.Certificate.SharedKeys.v10409, maskMove13), (EN.Certificate.SharedKeys.v13594, maskMove14), (EN.Certificate.SharedKeys.v13598, maskMove15), (EN.Certificate.SharedKeys.v14646, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1194745) 67108864, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05441, maskMove18), (EN.Certificate.SharedKeys.v16337, maskMove30), (EN.Certificate.SharedKeys.v17115, maskMove31), (EN.Certificate.SharedKeys.v17123, maskMove32), (EN.Certificate.SharedKeys.v18720, maskMove33), (EN.Certificate.SharedKeys.v18223, maskMove34), (EN.Certificate.SharedKeys.v19104, maskMove35), (EN.Certificate.SharedKeys.v22331, maskMove36), (EN.Certificate.SharedKeys.v22970, maskMove37), (EN.Certificate.SharedKeys.v18227, maskMove38), (EN.Certificate.SharedKeys.v22339, maskMove39), (EN.Certificate.SharedKeys.v19121, maskMove40), (EN.Certificate.SharedKeys.v22981, maskMove41), (EN.Certificate.SharedKeys.v25674, maskMove42), (EN.Certificate.SharedKeys.v26176, maskMove43), (EN.Certificate.SharedKeys.v26187, maskMove44), (EN.Certificate.SharedKeys.v27029, maskMove45), (EN.Certificate.SharedKeys.v24552, maskMove46), (EN.Certificate.SharedKeys.v24900, maskMove47), (EN.Certificate.SharedKeys.v24915, maskMove48), (EN.Certificate.SharedKeys.v27316, maskMove49), (EN.Certificate.SharedKeys.v27523, maskMove50), (EN.Certificate.SharedKeys.v27828, maskMove51), (EN.Certificate.SharedKeys.v28495, maskMove52), (EN.Certificate.SharedKeys.v29156, maskMove53), (EN.Certificate.SharedKeys.v27539, maskMove54), (EN.Certificate.SharedKeys.v28504, maskMove55), (EN.Certificate.SharedKeys.v27846, maskMove56), (EN.Certificate.SharedKeys.v29166, maskMove57), (EN.Certificate.SharedKeys.v29689, maskMove58), (EN.Certificate.SharedKeys.v29803, maskMove59), (EN.Certificate.SharedKeys.v29809, maskMove60), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-27929) 16777216, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05440, maskMove18), (EN.Certificate.SharedKeys.v16900, maskMove62), (EN.Certificate.SharedKeys.v17115, maskMove31), (EN.Certificate.SharedKeys.v18617, maskMove63), (EN.Certificate.SharedKeys.v18720, maskMove33), (EN.Certificate.SharedKeys.v18966, maskMove64), (EN.Certificate.SharedKeys.v19104, maskMove35), (EN.Certificate.SharedKeys.v22889, maskMove65), (EN.Certificate.SharedKeys.v22970, maskMove37), (EN.Certificate.SharedKeys.v22157, maskMove66), (EN.Certificate.SharedKeys.v22339, maskMove39), (EN.Certificate.SharedKeys.v22897, maskMove67), (EN.Certificate.SharedKeys.v22981, maskMove41), (EN.Certificate.SharedKeys.v26066, maskMove68), (EN.Certificate.SharedKeys.v26176, maskMove43), (EN.Certificate.SharedKeys.v26991, maskMove69), (EN.Certificate.SharedKeys.v27029, maskMove45), (EN.Certificate.SharedKeys.v24861, maskMove70), (EN.Certificate.SharedKeys.v24900, maskMove47), (EN.Certificate.SharedKeys.v27294, maskMove71), (EN.Certificate.SharedKeys.v27316, maskMove49), (EN.Certificate.SharedKeys.v27762, maskMove72), (EN.Certificate.SharedKeys.v27828, maskMove51), (EN.Certificate.SharedKeys.v29090, maskMove73), (EN.Certificate.SharedKeys.v29156, maskMove53), (EN.Certificate.SharedKeys.v28449, maskMove74), (EN.Certificate.SharedKeys.v28504, maskMove55), (EN.Certificate.SharedKeys.v29100, maskMove75), (EN.Certificate.SharedKeys.v29166, maskMove57), (EN.Certificate.SharedKeys.v29737, maskMove76), (EN.Certificate.SharedKeys.v29803, maskMove59), (EN.Certificate.SharedKeys.v29849, maskMove77), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1441873) 33554432, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05439, maskMove18), (EN.Certificate.SharedKeys.v16907, maskMove78), (EN.Certificate.SharedKeys.v17123, maskMove32), (EN.Certificate.SharedKeys.v18617, maskMove63), (EN.Certificate.SharedKeys.v18720, maskMove33), (EN.Certificate.SharedKeys.v22149, maskMove79), (EN.Certificate.SharedKeys.v22331, maskMove36), (EN.Certificate.SharedKeys.v22889, maskMove65), (EN.Certificate.SharedKeys.v22970, maskMove37), (EN.Certificate.SharedKeys.v18972, maskMove80), (EN.Certificate.SharedKeys.v19121, maskMove40), (EN.Certificate.SharedKeys.v22897, maskMove67), (EN.Certificate.SharedKeys.v22981, maskMove41), (EN.Certificate.SharedKeys.v26077, maskMove81), (EN.Certificate.SharedKeys.v26187, maskMove44), (EN.Certificate.SharedKeys.v26991, maskMove69), (EN.Certificate.SharedKeys.v27029, maskMove45), (EN.Certificate.SharedKeys.v24866, maskMove82), (EN.Certificate.SharedKeys.v24915, maskMove48), (EN.Certificate.SharedKeys.v27294, maskMove71), (EN.Certificate.SharedKeys.v27316, maskMove49), (EN.Certificate.SharedKeys.v28440, maskMove83), (EN.Certificate.SharedKeys.v28495, maskMove52), (EN.Certificate.SharedKeys.v29090, maskMove73), (EN.Certificate.SharedKeys.v29156, maskMove53), (EN.Certificate.SharedKeys.v27777, maskMove84), (EN.Certificate.SharedKeys.v27846, maskMove56), (EN.Certificate.SharedKeys.v29100, maskMove75), (EN.Certificate.SharedKeys.v29166, maskMove57), (EN.Certificate.SharedKeys.v29743, maskMove85), (EN.Certificate.SharedKeys.v29809, maskMove60), (EN.Certificate.SharedKeys.v29849, maskMove77), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-14838971) 67108864, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05438, maskMove18), (EN.Certificate.SharedKeys.v17978, maskMove86), (EN.Certificate.SharedKeys.v18223, maskMove34), (EN.Certificate.SharedKeys.v18966, maskMove64), (EN.Certificate.SharedKeys.v19104, maskMove35), (EN.Certificate.SharedKeys.v22149, maskMove79), (EN.Certificate.SharedKeys.v22331, maskMove36), (EN.Certificate.SharedKeys.v22889, maskMove65), (EN.Certificate.SharedKeys.v22970, maskMove37), (EN.Certificate.SharedKeys.v24631, maskMove87), (EN.Certificate.SharedKeys.v25674, maskMove42), (EN.Certificate.SharedKeys.v26066, maskMove68), (EN.Certificate.SharedKeys.v26176, maskMove43), (EN.Certificate.SharedKeys.v26077, maskMove81), (EN.Certificate.SharedKeys.v26187, maskMove44), (EN.Certificate.SharedKeys.v26991, maskMove69), (EN.Certificate.SharedKeys.v27029, maskMove45), (EN.Certificate.SharedKeys.v27447, maskMove88), (EN.Certificate.SharedKeys.v27523, maskMove50), (EN.Certificate.SharedKeys.v27762, maskMove72), (EN.Certificate.SharedKeys.v27828, maskMove51), (EN.Certificate.SharedKeys.v28440, maskMove83), (EN.Certificate.SharedKeys.v28495, maskMove52), (EN.Certificate.SharedKeys.v29090, maskMove73), (EN.Certificate.SharedKeys.v29156, maskMove53), (EN.Certificate.SharedKeys.v29667, maskMove89), (EN.Certificate.SharedKeys.v29689, maskMove58), (EN.Certificate.SharedKeys.v29737, maskMove76), (EN.Certificate.SharedKeys.v29803, maskMove59), (EN.Certificate.SharedKeys.v29743, maskMove85), (EN.Certificate.SharedKeys.v29809, maskMove60), (EN.Certificate.SharedKeys.v29849, maskMove77), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-10432687) 67108864, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05437, maskMove18), (EN.Certificate.SharedKeys.v17981, maskMove90), (EN.Certificate.SharedKeys.v18227, maskMove38), (EN.Certificate.SharedKeys.v22157, maskMove66), (EN.Certificate.SharedKeys.v22339, maskMove39), (EN.Certificate.SharedKeys.v18972, maskMove80), (EN.Certificate.SharedKeys.v19121, maskMove40), (EN.Certificate.SharedKeys.v22897, maskMove67), (EN.Certificate.SharedKeys.v22981, maskMove41), (EN.Certificate.SharedKeys.v24631, maskMove87), (EN.Certificate.SharedKeys.v25674, maskMove42), (EN.Certificate.SharedKeys.v26066, maskMove68), (EN.Certificate.SharedKeys.v26176, maskMove43), (EN.Certificate.SharedKeys.v26077, maskMove81), (EN.Certificate.SharedKeys.v26187, maskMove44), (EN.Certificate.SharedKeys.v26991, maskMove69), (EN.Certificate.SharedKeys.v27029, maskMove45), (EN.Certificate.SharedKeys.v27460, maskMove91), (EN.Certificate.SharedKeys.v27539, maskMove54), (EN.Certificate.SharedKeys.v28449, maskMove74), (EN.Certificate.SharedKeys.v28504, maskMove55), (EN.Certificate.SharedKeys.v27777, maskMove84), (EN.Certificate.SharedKeys.v27846, maskMove56), (EN.Certificate.SharedKeys.v29100, maskMove75), (EN.Certificate.SharedKeys.v29166, maskMove57), (EN.Certificate.SharedKeys.v29667, maskMove89), (EN.Certificate.SharedKeys.v29689, maskMove58), (EN.Certificate.SharedKeys.v29737, maskMove76), (EN.Certificate.SharedKeys.v29803, maskMove59), (EN.Certificate.SharedKeys.v29743, maskMove85), (EN.Certificate.SharedKeys.v29809, maskMove60), (EN.Certificate.SharedKeys.v29849, maskMove77), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3397097) 33554432, #[(⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05436, maskMove18), (EN.Certificate.SharedKeys.v24470, maskMove92), (EN.Certificate.SharedKeys.v24552, maskMove46), (EN.Certificate.SharedKeys.v24861, maskMove70), (EN.Certificate.SharedKeys.v24900, maskMove47), (EN.Certificate.SharedKeys.v24866, maskMove82), (EN.Certificate.SharedKeys.v24915, maskMove48), (EN.Certificate.SharedKeys.v27294, maskMove71), (EN.Certificate.SharedKeys.v27316, maskMove49), (EN.Certificate.SharedKeys.v27447, maskMove88), (EN.Certificate.SharedKeys.v27523, maskMove50), (EN.Certificate.SharedKeys.v27762, maskMove72), (EN.Certificate.SharedKeys.v27828, maskMove51), (EN.Certificate.SharedKeys.v28440, maskMove83), (EN.Certificate.SharedKeys.v28495, maskMove52), (EN.Certificate.SharedKeys.v29090, maskMove73), (EN.Certificate.SharedKeys.v29156, maskMove53), (EN.Certificate.SharedKeys.v27460, maskMove91), (EN.Certificate.SharedKeys.v27539, maskMove54), (EN.Certificate.SharedKeys.v28449, maskMove74), (EN.Certificate.SharedKeys.v28504, maskMove55), (EN.Certificate.SharedKeys.v27777, maskMove84), (EN.Certificate.SharedKeys.v27846, maskMove56), (EN.Certificate.SharedKeys.v29100, maskMove75), (EN.Certificate.SharedKeys.v29166, maskMove57), (EN.Certificate.SharedKeys.v29667, maskMove89), (EN.Certificate.SharedKeys.v29689, maskMove58), (EN.Certificate.SharedKeys.v29737, maskMove76), (EN.Certificate.SharedKeys.v29803, maskMove59), (EN.Certificate.SharedKeys.v29743, maskMove85), (EN.Certificate.SharedKeys.v29809, maskMove60), (EN.Certificate.SharedKeys.v29849, maskMove77), (EN.Certificate.SharedKeys.v29895, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3660417) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02528, maskMove0), (EN.Certificate.SharedKeys.v05448, maskMove1), (EN.Certificate.SharedKeys.v09518, maskMove2), (EN.Certificate.SharedKeys.v09573, maskMove93), (EN.Certificate.SharedKeys.v12762, maskMove4), (EN.Certificate.SharedKeys.v07593, maskMove94), (EN.Certificate.SharedKeys.v10370, maskMove6), (EN.Certificate.SharedKeys.v12811, maskMove95), (EN.Certificate.SharedKeys.v13528, maskMove96), (EN.Certificate.SharedKeys.v07611, maskMove9), (EN.Certificate.SharedKeys.v12784, maskMove10), (EN.Certificate.SharedKeys.v10351, maskMove11), (EN.Certificate.SharedKeys.v13562, maskMove12), (EN.Certificate.SharedKeys.v10353, maskMove13), (EN.Certificate.SharedKeys.v13565, maskMove97), (EN.Certificate.SharedKeys.v13577, maskMove15), (EN.Certificate.SharedKeys.v14640, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1053377) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02531, maskMove0), (EN.Certificate.SharedKeys.v05475, maskMove26), (EN.Certificate.SharedKeys.v07573, maskMove98), (EN.Certificate.SharedKeys.v09609, maskMove27), (EN.Certificate.SharedKeys.v10315, maskMove21), (EN.Certificate.SharedKeys.v09571, maskMove99), (EN.Certificate.SharedKeys.v12760, maskMove24), (EN.Certificate.SharedKeys.v12810, maskMove100), (EN.Certificate.SharedKeys.v13527, maskMove25), (EN.Certificate.SharedKeys.v07593, maskMove94), (EN.Certificate.SharedKeys.v10370, maskMove6), (EN.Certificate.SharedKeys.v12811, maskMove95), (EN.Certificate.SharedKeys.v13528, maskMove96), (EN.Certificate.SharedKeys.v10353, maskMove13), (EN.Certificate.SharedKeys.v13565, maskMove97), (EN.Certificate.SharedKeys.v13577, maskMove15), (EN.Certificate.SharedKeys.v14640, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1240039) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02529, maskMove0), (EN.Certificate.SharedKeys.v05446, maskMove101), (EN.Certificate.SharedKeys.v09515, maskMove22), (EN.Certificate.SharedKeys.v07591, maskMove102), (EN.Certificate.SharedKeys.v10367, maskMove23), (EN.Certificate.SharedKeys.v09571, maskMove99), (EN.Certificate.SharedKeys.v12760, maskMove24), (EN.Certificate.SharedKeys.v12810, maskMove100), (EN.Certificate.SharedKeys.v13527, maskMove25), (EN.Certificate.SharedKeys.v07611, maskMove9), (EN.Certificate.SharedKeys.v12784, maskMove10), (EN.Certificate.SharedKeys.v10351, maskMove11), (EN.Certificate.SharedKeys.v13562, maskMove12), (EN.Certificate.SharedKeys.v10353, maskMove13), (EN.Certificate.SharedKeys.v13565, maskMove97), (EN.Certificate.SharedKeys.v13577, maskMove15), (EN.Certificate.SharedKeys.v14640, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1379811) 16777216, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02536, maskMove0), (EN.Certificate.SharedKeys.v05418, maskMove18), (EN.Certificate.SharedKeys.v07572, maskMove19), (EN.Certificate.SharedKeys.v07573, maskMove98), (EN.Certificate.SharedKeys.v10315, maskMove21), (EN.Certificate.SharedKeys.v09515, maskMove22), (EN.Certificate.SharedKeys.v10367, maskMove23), (EN.Certificate.SharedKeys.v12760, maskMove24), (EN.Certificate.SharedKeys.v13527, maskMove25), (EN.Certificate.SharedKeys.v09518, maskMove2), (EN.Certificate.SharedKeys.v12762, maskMove4), (EN.Certificate.SharedKeys.v10370, maskMove6), (EN.Certificate.SharedKeys.v13528, maskMove96), (EN.Certificate.SharedKeys.v12784, maskMove10), (EN.Certificate.SharedKeys.v13562, maskMove12), (EN.Certificate.SharedKeys.v13565, maskMove97), (EN.Certificate.SharedKeys.v14640, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7997575) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02532, maskMove103), (EN.Certificate.SharedKeys.v05473, maskMove104), (EN.Certificate.SharedKeys.v07572, maskMove19), (EN.Certificate.SharedKeys.v09609, maskMove27), (EN.Certificate.SharedKeys.v10315, maskMove21), (EN.Certificate.SharedKeys.v07591, maskMove102), (EN.Certificate.SharedKeys.v10367, maskMove23), (EN.Certificate.SharedKeys.v12810, maskMove100), (EN.Certificate.SharedKeys.v13527, maskMove25), (EN.Certificate.SharedKeys.v09573, maskMove93), (EN.Certificate.SharedKeys.v12762, maskMove4), (EN.Certificate.SharedKeys.v12811, maskMove95), (EN.Certificate.SharedKeys.v13528, maskMove96), (EN.Certificate.SharedKeys.v10351, maskMove11), (EN.Certificate.SharedKeys.v13562, maskMove12), (EN.Certificate.SharedKeys.v13577, maskMove15), (EN.Certificate.SharedKeys.v14640, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (829999) 67108864, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05448, maskMove18), (EN.Certificate.SharedKeys.v16338, maskMove30), (EN.Certificate.SharedKeys.v17116, maskMove31), (EN.Certificate.SharedKeys.v17121, maskMove32), (EN.Certificate.SharedKeys.v18722, maskMove33), (EN.Certificate.SharedKeys.v18220, maskMove34), (EN.Certificate.SharedKeys.v19106, maskMove35), (EN.Certificate.SharedKeys.v22332, maskMove36), (EN.Certificate.SharedKeys.v22973, maskMove37), (EN.Certificate.SharedKeys.v18230, maskMove38), (EN.Certificate.SharedKeys.v22338, maskMove39), (EN.Certificate.SharedKeys.v19119, maskMove40), (EN.Certificate.SharedKeys.v22978, maskMove41), (EN.Certificate.SharedKeys.v25673, maskMove42), (EN.Certificate.SharedKeys.v26179, maskMove43), (EN.Certificate.SharedKeys.v26184, maskMove44), (EN.Certificate.SharedKeys.v27030, maskMove45), (EN.Certificate.SharedKeys.v24553, maskMove46), (EN.Certificate.SharedKeys.v24902, maskMove47), (EN.Certificate.SharedKeys.v24913, maskMove48), (EN.Certificate.SharedKeys.v27317, maskMove49), (EN.Certificate.SharedKeys.v27526, maskMove50), (EN.Certificate.SharedKeys.v27831, maskMove51), (EN.Certificate.SharedKeys.v28496, maskMove52), (EN.Certificate.SharedKeys.v29157, maskMove53), (EN.Certificate.SharedKeys.v27536, maskMove54), (EN.Certificate.SharedKeys.v28503, maskMove55), (EN.Certificate.SharedKeys.v27843, maskMove56), (EN.Certificate.SharedKeys.v29165, maskMove57), (EN.Certificate.SharedKeys.v29690, maskMove58), (EN.Certificate.SharedKeys.v29804, maskMove59), (EN.Certificate.SharedKeys.v29808, maskMove60), (EN.Certificate.SharedKeys.v29896, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1365331) 33554432, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05447, maskMove18), (EN.Certificate.SharedKeys.v16902, maskMove62), (EN.Certificate.SharedKeys.v17116, maskMove31), (EN.Certificate.SharedKeys.v18619, maskMove63), (EN.Certificate.SharedKeys.v18722, maskMove33), (EN.Certificate.SharedKeys.v18967, maskMove64), (EN.Certificate.SharedKeys.v19106, maskMove35), (EN.Certificate.SharedKeys.v22891, maskMove65), (EN.Certificate.SharedKeys.v22973, maskMove37), (EN.Certificate.SharedKeys.v22156, maskMove66), (EN.Certificate.SharedKeys.v22338, maskMove39), (EN.Certificate.SharedKeys.v22895, maskMove67), (EN.Certificate.SharedKeys.v22978, maskMove41), (EN.Certificate.SharedKeys.v26069, maskMove68), (EN.Certificate.SharedKeys.v26179, maskMove43), (EN.Certificate.SharedKeys.v26992, maskMove69), (EN.Certificate.SharedKeys.v27030, maskMove45), (EN.Certificate.SharedKeys.v24863, maskMove70), (EN.Certificate.SharedKeys.v24902, maskMove47), (EN.Certificate.SharedKeys.v27295, maskMove71), (EN.Certificate.SharedKeys.v27317, maskMove49), (EN.Certificate.SharedKeys.v27765, maskMove72), (EN.Certificate.SharedKeys.v27831, maskMove51), (EN.Certificate.SharedKeys.v29091, maskMove73), (EN.Certificate.SharedKeys.v29157, maskMove53), (EN.Certificate.SharedKeys.v28448, maskMove74), (EN.Certificate.SharedKeys.v28503, maskMove55), (EN.Certificate.SharedKeys.v29099, maskMove75), (EN.Certificate.SharedKeys.v29165, maskMove57), (EN.Certificate.SharedKeys.v29738, maskMove76), (EN.Certificate.SharedKeys.v29804, maskMove59), (EN.Certificate.SharedKeys.v29850, maskMove77), (EN.Certificate.SharedKeys.v29896, maskMove61)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05728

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
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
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
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (585423) 67108864, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05446, maskMove0), (EN.Certificate.SharedKeys.v16905, maskMove1), (EN.Certificate.SharedKeys.v17121, maskMove2), (EN.Certificate.SharedKeys.v18619, maskMove3), (EN.Certificate.SharedKeys.v18722, maskMove4), (EN.Certificate.SharedKeys.v22150, maskMove5), (EN.Certificate.SharedKeys.v22332, maskMove6), (EN.Certificate.SharedKeys.v22891, maskMove7), (EN.Certificate.SharedKeys.v22973, maskMove8), (EN.Certificate.SharedKeys.v18971, maskMove9), (EN.Certificate.SharedKeys.v19119, maskMove10), (EN.Certificate.SharedKeys.v22895, maskMove11), (EN.Certificate.SharedKeys.v22978, maskMove12), (EN.Certificate.SharedKeys.v26074, maskMove13), (EN.Certificate.SharedKeys.v26184, maskMove14), (EN.Certificate.SharedKeys.v26992, maskMove15), (EN.Certificate.SharedKeys.v27030, maskMove16), (EN.Certificate.SharedKeys.v24865, maskMove17), (EN.Certificate.SharedKeys.v24913, maskMove18), (EN.Certificate.SharedKeys.v27295, maskMove19), (EN.Certificate.SharedKeys.v27317, maskMove20), (EN.Certificate.SharedKeys.v28441, maskMove21), (EN.Certificate.SharedKeys.v28496, maskMove22), (EN.Certificate.SharedKeys.v29091, maskMove23), (EN.Certificate.SharedKeys.v29157, maskMove24), (EN.Certificate.SharedKeys.v27774, maskMove25), (EN.Certificate.SharedKeys.v27843, maskMove26), (EN.Certificate.SharedKeys.v29099, maskMove27), (EN.Certificate.SharedKeys.v29165, maskMove28), (EN.Certificate.SharedKeys.v29742, maskMove29), (EN.Certificate.SharedKeys.v29808, maskMove30), (EN.Certificate.SharedKeys.v29850, maskMove31), (EN.Certificate.SharedKeys.v29896, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-14216499) 67108864, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05445, maskMove0), (EN.Certificate.SharedKeys.v17976, maskMove33), (EN.Certificate.SharedKeys.v18220, maskMove34), (EN.Certificate.SharedKeys.v18967, maskMove35), (EN.Certificate.SharedKeys.v19106, maskMove36), (EN.Certificate.SharedKeys.v22150, maskMove5), (EN.Certificate.SharedKeys.v22332, maskMove6), (EN.Certificate.SharedKeys.v22891, maskMove7), (EN.Certificate.SharedKeys.v22973, maskMove8), (EN.Certificate.SharedKeys.v24628, maskMove37), (EN.Certificate.SharedKeys.v25673, maskMove38), (EN.Certificate.SharedKeys.v26069, maskMove39), (EN.Certificate.SharedKeys.v26179, maskMove40), (EN.Certificate.SharedKeys.v26074, maskMove13), (EN.Certificate.SharedKeys.v26184, maskMove14), (EN.Certificate.SharedKeys.v26992, maskMove15), (EN.Certificate.SharedKeys.v27030, maskMove16), (EN.Certificate.SharedKeys.v27446, maskMove41), (EN.Certificate.SharedKeys.v27526, maskMove42), (EN.Certificate.SharedKeys.v27765, maskMove43), (EN.Certificate.SharedKeys.v27831, maskMove44), (EN.Certificate.SharedKeys.v28441, maskMove21), (EN.Certificate.SharedKeys.v28496, maskMove22), (EN.Certificate.SharedKeys.v29091, maskMove23), (EN.Certificate.SharedKeys.v29157, maskMove24), (EN.Certificate.SharedKeys.v29668, maskMove45), (EN.Certificate.SharedKeys.v29690, maskMove46), (EN.Certificate.SharedKeys.v29738, maskMove47), (EN.Certificate.SharedKeys.v29804, maskMove48), (EN.Certificate.SharedKeys.v29742, maskMove29), (EN.Certificate.SharedKeys.v29808, maskMove30), (EN.Certificate.SharedKeys.v29850, maskMove31), (EN.Certificate.SharedKeys.v29896, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2337619) 16777216, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05444, maskMove0), (EN.Certificate.SharedKeys.v17984, maskMove49), (EN.Certificate.SharedKeys.v18230, maskMove50), (EN.Certificate.SharedKeys.v22156, maskMove51), (EN.Certificate.SharedKeys.v22338, maskMove52), (EN.Certificate.SharedKeys.v18971, maskMove9), (EN.Certificate.SharedKeys.v19119, maskMove10), (EN.Certificate.SharedKeys.v22895, maskMove11), (EN.Certificate.SharedKeys.v22978, maskMove12), (EN.Certificate.SharedKeys.v24628, maskMove37), (EN.Certificate.SharedKeys.v25673, maskMove38), (EN.Certificate.SharedKeys.v26069, maskMove39), (EN.Certificate.SharedKeys.v26179, maskMove40), (EN.Certificate.SharedKeys.v26074, maskMove13), (EN.Certificate.SharedKeys.v26184, maskMove14), (EN.Certificate.SharedKeys.v26992, maskMove15), (EN.Certificate.SharedKeys.v27030, maskMove16), (EN.Certificate.SharedKeys.v27458, maskMove53), (EN.Certificate.SharedKeys.v27536, maskMove54), (EN.Certificate.SharedKeys.v28448, maskMove55), (EN.Certificate.SharedKeys.v28503, maskMove56), (EN.Certificate.SharedKeys.v27774, maskMove25), (EN.Certificate.SharedKeys.v27843, maskMove26), (EN.Certificate.SharedKeys.v29099, maskMove27), (EN.Certificate.SharedKeys.v29165, maskMove28), (EN.Certificate.SharedKeys.v29668, maskMove45), (EN.Certificate.SharedKeys.v29690, maskMove46), (EN.Certificate.SharedKeys.v29738, maskMove47), (EN.Certificate.SharedKeys.v29804, maskMove48), (EN.Certificate.SharedKeys.v29742, maskMove29), (EN.Certificate.SharedKeys.v29808, maskMove30), (EN.Certificate.SharedKeys.v29850, maskMove31), (EN.Certificate.SharedKeys.v29896, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2456691) 67108864, #[(⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05443, maskMove0), (EN.Certificate.SharedKeys.v24471, maskMove57), (EN.Certificate.SharedKeys.v24553, maskMove58), (EN.Certificate.SharedKeys.v24863, maskMove59), (EN.Certificate.SharedKeys.v24902, maskMove60), (EN.Certificate.SharedKeys.v24865, maskMove17), (EN.Certificate.SharedKeys.v24913, maskMove18), (EN.Certificate.SharedKeys.v27295, maskMove19), (EN.Certificate.SharedKeys.v27317, maskMove20), (EN.Certificate.SharedKeys.v27446, maskMove41), (EN.Certificate.SharedKeys.v27526, maskMove42), (EN.Certificate.SharedKeys.v27765, maskMove43), (EN.Certificate.SharedKeys.v27831, maskMove44), (EN.Certificate.SharedKeys.v28441, maskMove21), (EN.Certificate.SharedKeys.v28496, maskMove22), (EN.Certificate.SharedKeys.v29091, maskMove23), (EN.Certificate.SharedKeys.v29157, maskMove24), (EN.Certificate.SharedKeys.v27458, maskMove53), (EN.Certificate.SharedKeys.v27536, maskMove54), (EN.Certificate.SharedKeys.v28448, maskMove55), (EN.Certificate.SharedKeys.v28503, maskMove56), (EN.Certificate.SharedKeys.v27774, maskMove25), (EN.Certificate.SharedKeys.v27843, maskMove26), (EN.Certificate.SharedKeys.v29099, maskMove27), (EN.Certificate.SharedKeys.v29165, maskMove28), (EN.Certificate.SharedKeys.v29668, maskMove45), (EN.Certificate.SharedKeys.v29690, maskMove46), (EN.Certificate.SharedKeys.v29738, maskMove47), (EN.Certificate.SharedKeys.v29804, maskMove48), (EN.Certificate.SharedKeys.v29742, maskMove29), (EN.Certificate.SharedKeys.v29808, maskMove30), (EN.Certificate.SharedKeys.v29850, maskMove31), (EN.Certificate.SharedKeys.v29896, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4183227) 33554432, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44025, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05453, maskMove0), (EN.Certificate.SharedKeys.v16339, maskMove61), (EN.Certificate.SharedKeys.v17124, maskMove62), (EN.Certificate.SharedKeys.v17124, maskMove2), (EN.Certificate.SharedKeys.v18723, maskMove4), (EN.Certificate.SharedKeys.v18237, maskMove34), (EN.Certificate.SharedKeys.v19122, maskMove36), (EN.Certificate.SharedKeys.v22341, maskMove6), (EN.Certificate.SharedKeys.v22982, maskMove8), (EN.Certificate.SharedKeys.v18237, maskMove50), (EN.Certificate.SharedKeys.v22341, maskMove52), (EN.Certificate.SharedKeys.v19122, maskMove10), (EN.Certificate.SharedKeys.v22982, maskMove12), (EN.Certificate.SharedKeys.v25682, maskMove38), (EN.Certificate.SharedKeys.v26188, maskMove40), (EN.Certificate.SharedKeys.v26188, maskMove14), (EN.Certificate.SharedKeys.v27031, maskMove16), (EN.Certificate.SharedKeys.v24543, maskMove58), (EN.Certificate.SharedKeys.v24903, maskMove60), (EN.Certificate.SharedKeys.v24903, maskMove18), (EN.Certificate.SharedKeys.v27318, maskMove20), (EN.Certificate.SharedKeys.v27527, maskMove42), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v28505, maskMove22), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v27527, maskMove54), (EN.Certificate.SharedKeys.v28505, maskMove56), (EN.Certificate.SharedKeys.v27832, maskMove26), (EN.Certificate.SharedKeys.v29167, maskMove28), (EN.Certificate.SharedKeys.v29691, maskMove46), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29810, maskMove30), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (64163) 4194304, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05452, maskMove63), (EN.Certificate.SharedKeys.v16908, maskMove64), (EN.Certificate.SharedKeys.v17124, maskMove62), (EN.Certificate.SharedKeys.v18620, maskMove3), (EN.Certificate.SharedKeys.v18723, maskMove4), (EN.Certificate.SharedKeys.v18973, maskMove35), (EN.Certificate.SharedKeys.v19122, maskMove36), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v22982, maskMove8), (EN.Certificate.SharedKeys.v22160, maskMove51), (EN.Certificate.SharedKeys.v22341, maskMove52), (EN.Certificate.SharedKeys.v22898, maskMove11), (EN.Certificate.SharedKeys.v22982, maskMove12), (EN.Certificate.SharedKeys.v26078, maskMove39), (EN.Certificate.SharedKeys.v26188, maskMove40), (EN.Certificate.SharedKeys.v26993, maskMove15), (EN.Certificate.SharedKeys.v27031, maskMove16), (EN.Certificate.SharedKeys.v24856, maskMove65), (EN.Certificate.SharedKeys.v24903, maskMove60), (EN.Certificate.SharedKeys.v27290, maskMove66), (EN.Certificate.SharedKeys.v27318, maskMove20), (EN.Certificate.SharedKeys.v27766, maskMove43), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v29101, maskMove23), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v28450, maskMove55), (EN.Certificate.SharedKeys.v28505, maskMove56), (EN.Certificate.SharedKeys.v29101, maskMove27), (EN.Certificate.SharedKeys.v29167, maskMove28), (EN.Certificate.SharedKeys.v29744, maskMove47), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29851, maskMove31), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (64163) 4194304, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05452, maskMove63), (EN.Certificate.SharedKeys.v16908, maskMove64), (EN.Certificate.SharedKeys.v17124, maskMove62), (EN.Certificate.SharedKeys.v18620, maskMove3), (EN.Certificate.SharedKeys.v18723, maskMove4), (EN.Certificate.SharedKeys.v18973, maskMove35), (EN.Certificate.SharedKeys.v19122, maskMove36), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v22982, maskMove8), (EN.Certificate.SharedKeys.v22160, maskMove51), (EN.Certificate.SharedKeys.v22341, maskMove52), (EN.Certificate.SharedKeys.v22898, maskMove11), (EN.Certificate.SharedKeys.v22982, maskMove12), (EN.Certificate.SharedKeys.v26078, maskMove39), (EN.Certificate.SharedKeys.v26188, maskMove40), (EN.Certificate.SharedKeys.v26993, maskMove15), (EN.Certificate.SharedKeys.v27031, maskMove16), (EN.Certificate.SharedKeys.v24856, maskMove65), (EN.Certificate.SharedKeys.v24903, maskMove60), (EN.Certificate.SharedKeys.v27290, maskMove66), (EN.Certificate.SharedKeys.v27318, maskMove20), (EN.Certificate.SharedKeys.v27766, maskMove43), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v29101, maskMove23), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v28450, maskMove55), (EN.Certificate.SharedKeys.v28505, maskMove56), (EN.Certificate.SharedKeys.v29101, maskMove27), (EN.Certificate.SharedKeys.v29167, maskMove28), (EN.Certificate.SharedKeys.v29744, maskMove47), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29851, maskMove31), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4978879) 67108864, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05451, maskMove63), (EN.Certificate.SharedKeys.v17985, maskMove67), (EN.Certificate.SharedKeys.v18237, maskMove34), (EN.Certificate.SharedKeys.v18973, maskMove35), (EN.Certificate.SharedKeys.v19122, maskMove36), (EN.Certificate.SharedKeys.v22160, maskMove5), (EN.Certificate.SharedKeys.v22341, maskMove6), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v22982, maskMove8), (EN.Certificate.SharedKeys.v24645, maskMove37), (EN.Certificate.SharedKeys.v25682, maskMove38), (EN.Certificate.SharedKeys.v26078, maskMove39), (EN.Certificate.SharedKeys.v26188, maskMove40), (EN.Certificate.SharedKeys.v26078, maskMove13), (EN.Certificate.SharedKeys.v26188, maskMove14), (EN.Certificate.SharedKeys.v26993, maskMove15), (EN.Certificate.SharedKeys.v27031, maskMove16), (EN.Certificate.SharedKeys.v27449, maskMove68), (EN.Certificate.SharedKeys.v27527, maskMove42), (EN.Certificate.SharedKeys.v27766, maskMove43), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v28450, maskMove21), (EN.Certificate.SharedKeys.v28505, maskMove22), (EN.Certificate.SharedKeys.v29101, maskMove23), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v29669, maskMove45), (EN.Certificate.SharedKeys.v29691, maskMove46), (EN.Certificate.SharedKeys.v29744, maskMove47), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29744, maskMove29), (EN.Certificate.SharedKeys.v29810, maskMove30), (EN.Certificate.SharedKeys.v29851, maskMove31), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4978879) 67108864, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05451, maskMove63), (EN.Certificate.SharedKeys.v17985, maskMove67), (EN.Certificate.SharedKeys.v18237, maskMove34), (EN.Certificate.SharedKeys.v18973, maskMove35), (EN.Certificate.SharedKeys.v19122, maskMove36), (EN.Certificate.SharedKeys.v22160, maskMove5), (EN.Certificate.SharedKeys.v22341, maskMove6), (EN.Certificate.SharedKeys.v22898, maskMove7), (EN.Certificate.SharedKeys.v22982, maskMove8), (EN.Certificate.SharedKeys.v24645, maskMove37), (EN.Certificate.SharedKeys.v25682, maskMove38), (EN.Certificate.SharedKeys.v26078, maskMove39), (EN.Certificate.SharedKeys.v26188, maskMove40), (EN.Certificate.SharedKeys.v26078, maskMove13), (EN.Certificate.SharedKeys.v26188, maskMove14), (EN.Certificate.SharedKeys.v26993, maskMove15), (EN.Certificate.SharedKeys.v27031, maskMove16), (EN.Certificate.SharedKeys.v27449, maskMove68), (EN.Certificate.SharedKeys.v27527, maskMove42), (EN.Certificate.SharedKeys.v27766, maskMove43), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v28450, maskMove21), (EN.Certificate.SharedKeys.v28505, maskMove22), (EN.Certificate.SharedKeys.v29101, maskMove23), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v29669, maskMove45), (EN.Certificate.SharedKeys.v29691, maskMove46), (EN.Certificate.SharedKeys.v29744, maskMove47), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29744, maskMove29), (EN.Certificate.SharedKeys.v29810, maskMove30), (EN.Certificate.SharedKeys.v29851, maskMove31), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2469135) 67108864, #[(⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05450, maskMove0), (EN.Certificate.SharedKeys.v24462, maskMove57), (EN.Certificate.SharedKeys.v24543, maskMove58), (EN.Certificate.SharedKeys.v24856, maskMove65), (EN.Certificate.SharedKeys.v24903, maskMove60), (EN.Certificate.SharedKeys.v24856, maskMove17), (EN.Certificate.SharedKeys.v24903, maskMove18), (EN.Certificate.SharedKeys.v27290, maskMove66), (EN.Certificate.SharedKeys.v27318, maskMove20), (EN.Certificate.SharedKeys.v27449, maskMove68), (EN.Certificate.SharedKeys.v27527, maskMove42), (EN.Certificate.SharedKeys.v27766, maskMove43), (EN.Certificate.SharedKeys.v27832, maskMove44), (EN.Certificate.SharedKeys.v28450, maskMove21), (EN.Certificate.SharedKeys.v28505, maskMove22), (EN.Certificate.SharedKeys.v29101, maskMove23), (EN.Certificate.SharedKeys.v29167, maskMove24), (EN.Certificate.SharedKeys.v27449, maskMove53), (EN.Certificate.SharedKeys.v27527, maskMove54), (EN.Certificate.SharedKeys.v28450, maskMove55), (EN.Certificate.SharedKeys.v28505, maskMove56), (EN.Certificate.SharedKeys.v27766, maskMove25), (EN.Certificate.SharedKeys.v27832, maskMove26), (EN.Certificate.SharedKeys.v29101, maskMove27), (EN.Certificate.SharedKeys.v29167, maskMove28), (EN.Certificate.SharedKeys.v29669, maskMove45), (EN.Certificate.SharedKeys.v29691, maskMove46), (EN.Certificate.SharedKeys.v29744, maskMove47), (EN.Certificate.SharedKeys.v29810, maskMove48), (EN.Certificate.SharedKeys.v29744, maskMove29), (EN.Certificate.SharedKeys.v29810, maskMove30), (EN.Certificate.SharedKeys.v29851, maskMove31), (EN.Certificate.SharedKeys.v29897, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-13025117) 67108864, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44025, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05458, maskMove0), (EN.Certificate.SharedKeys.v16341, maskMove61), (EN.Certificate.SharedKeys.v17125, maskMove62), (EN.Certificate.SharedKeys.v17125, maskMove2), (EN.Certificate.SharedKeys.v18724, maskMove4), (EN.Certificate.SharedKeys.v18240, maskMove34), (EN.Certificate.SharedKeys.v19124, maskMove36), (EN.Certificate.SharedKeys.v22342, maskMove6), (EN.Certificate.SharedKeys.v22984, maskMove8), (EN.Certificate.SharedKeys.v18240, maskMove50), (EN.Certificate.SharedKeys.v22342, maskMove52), (EN.Certificate.SharedKeys.v19124, maskMove10), (EN.Certificate.SharedKeys.v22984, maskMove12), (EN.Certificate.SharedKeys.v25685, maskMove38), (EN.Certificate.SharedKeys.v26190, maskMove40), (EN.Certificate.SharedKeys.v26190, maskMove14), (EN.Certificate.SharedKeys.v27034, maskMove16), (EN.Certificate.SharedKeys.v24546, maskMove58), (EN.Certificate.SharedKeys.v24906, maskMove60), (EN.Certificate.SharedKeys.v24906, maskMove18), (EN.Certificate.SharedKeys.v27321, maskMove20), (EN.Certificate.SharedKeys.v27529, maskMove42), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v28509, maskMove22), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v27529, maskMove54), (EN.Certificate.SharedKeys.v28509, maskMove56), (EN.Certificate.SharedKeys.v27835, maskMove26), (EN.Certificate.SharedKeys.v29172, maskMove28), (EN.Certificate.SharedKeys.v29693, maskMove46), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29811, maskMove30), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-654027) 16777216, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05457, maskMove63), (EN.Certificate.SharedKeys.v16901, maskMove69), (EN.Certificate.SharedKeys.v17125, maskMove62), (EN.Certificate.SharedKeys.v18621, maskMove3), (EN.Certificate.SharedKeys.v18724, maskMove4), (EN.Certificate.SharedKeys.v18974, maskMove35), (EN.Certificate.SharedKeys.v19124, maskMove36), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v22984, maskMove8), (EN.Certificate.SharedKeys.v22161, maskMove51), (EN.Certificate.SharedKeys.v22342, maskMove52), (EN.Certificate.SharedKeys.v22899, maskMove11), (EN.Certificate.SharedKeys.v22984, maskMove12), (EN.Certificate.SharedKeys.v26080, maskMove39), (EN.Certificate.SharedKeys.v26190, maskMove40), (EN.Certificate.SharedKeys.v26996, maskMove15), (EN.Certificate.SharedKeys.v27034, maskMove16), (EN.Certificate.SharedKeys.v24859, maskMove65), (EN.Certificate.SharedKeys.v24906, maskMove60), (EN.Certificate.SharedKeys.v27292, maskMove66), (EN.Certificate.SharedKeys.v27321, maskMove20), (EN.Certificate.SharedKeys.v27768, maskMove43), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v29106, maskMove23), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v28454, maskMove55), (EN.Certificate.SharedKeys.v28509, maskMove56), (EN.Certificate.SharedKeys.v29106, maskMove27), (EN.Certificate.SharedKeys.v29172, maskMove28), (EN.Certificate.SharedKeys.v29745, maskMove47), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29852, maskMove31), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-654027) 16777216, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05457, maskMove63), (EN.Certificate.SharedKeys.v16901, maskMove69), (EN.Certificate.SharedKeys.v17125, maskMove62), (EN.Certificate.SharedKeys.v18621, maskMove3), (EN.Certificate.SharedKeys.v18724, maskMove4), (EN.Certificate.SharedKeys.v18974, maskMove35), (EN.Certificate.SharedKeys.v19124, maskMove36), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v22984, maskMove8), (EN.Certificate.SharedKeys.v22161, maskMove51), (EN.Certificate.SharedKeys.v22342, maskMove52), (EN.Certificate.SharedKeys.v22899, maskMove11), (EN.Certificate.SharedKeys.v22984, maskMove12), (EN.Certificate.SharedKeys.v26080, maskMove39), (EN.Certificate.SharedKeys.v26190, maskMove40), (EN.Certificate.SharedKeys.v26996, maskMove15), (EN.Certificate.SharedKeys.v27034, maskMove16), (EN.Certificate.SharedKeys.v24859, maskMove65), (EN.Certificate.SharedKeys.v24906, maskMove60), (EN.Certificate.SharedKeys.v27292, maskMove66), (EN.Certificate.SharedKeys.v27321, maskMove20), (EN.Certificate.SharedKeys.v27768, maskMove43), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v29106, maskMove23), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v28454, maskMove55), (EN.Certificate.SharedKeys.v28509, maskMove56), (EN.Certificate.SharedKeys.v29106, maskMove27), (EN.Certificate.SharedKeys.v29172, maskMove28), (EN.Certificate.SharedKeys.v29745, maskMove47), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29852, maskMove31), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-21976631) 67108864, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05456, maskMove63), (EN.Certificate.SharedKeys.v17987, maskMove67), (EN.Certificate.SharedKeys.v18240, maskMove34), (EN.Certificate.SharedKeys.v18974, maskMove35), (EN.Certificate.SharedKeys.v19124, maskMove36), (EN.Certificate.SharedKeys.v22161, maskMove5), (EN.Certificate.SharedKeys.v22342, maskMove6), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v22984, maskMove8), (EN.Certificate.SharedKeys.v24646, maskMove37), (EN.Certificate.SharedKeys.v25685, maskMove38), (EN.Certificate.SharedKeys.v26080, maskMove39), (EN.Certificate.SharedKeys.v26190, maskMove40), (EN.Certificate.SharedKeys.v26080, maskMove13), (EN.Certificate.SharedKeys.v26190, maskMove14), (EN.Certificate.SharedKeys.v26996, maskMove15), (EN.Certificate.SharedKeys.v27034, maskMove16), (EN.Certificate.SharedKeys.v27451, maskMove68), (EN.Certificate.SharedKeys.v27529, maskMove42), (EN.Certificate.SharedKeys.v27768, maskMove43), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v28454, maskMove21), (EN.Certificate.SharedKeys.v28509, maskMove22), (EN.Certificate.SharedKeys.v29106, maskMove23), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v29671, maskMove45), (EN.Certificate.SharedKeys.v29693, maskMove46), (EN.Certificate.SharedKeys.v29745, maskMove47), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29745, maskMove29), (EN.Certificate.SharedKeys.v29811, maskMove30), (EN.Certificate.SharedKeys.v29852, maskMove31), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-21976631) 67108864, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05456, maskMove63), (EN.Certificate.SharedKeys.v17987, maskMove67), (EN.Certificate.SharedKeys.v18240, maskMove34), (EN.Certificate.SharedKeys.v18974, maskMove35), (EN.Certificate.SharedKeys.v19124, maskMove36), (EN.Certificate.SharedKeys.v22161, maskMove5), (EN.Certificate.SharedKeys.v22342, maskMove6), (EN.Certificate.SharedKeys.v22899, maskMove7), (EN.Certificate.SharedKeys.v22984, maskMove8), (EN.Certificate.SharedKeys.v24646, maskMove37), (EN.Certificate.SharedKeys.v25685, maskMove38), (EN.Certificate.SharedKeys.v26080, maskMove39), (EN.Certificate.SharedKeys.v26190, maskMove40), (EN.Certificate.SharedKeys.v26080, maskMove13), (EN.Certificate.SharedKeys.v26190, maskMove14), (EN.Certificate.SharedKeys.v26996, maskMove15), (EN.Certificate.SharedKeys.v27034, maskMove16), (EN.Certificate.SharedKeys.v27451, maskMove68), (EN.Certificate.SharedKeys.v27529, maskMove42), (EN.Certificate.SharedKeys.v27768, maskMove43), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v28454, maskMove21), (EN.Certificate.SharedKeys.v28509, maskMove22), (EN.Certificate.SharedKeys.v29106, maskMove23), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v29671, maskMove45), (EN.Certificate.SharedKeys.v29693, maskMove46), (EN.Certificate.SharedKeys.v29745, maskMove47), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29745, maskMove29), (EN.Certificate.SharedKeys.v29811, maskMove30), (EN.Certificate.SharedKeys.v29852, maskMove31), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (5450201) 33554432, #[(⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05455, maskMove0), (EN.Certificate.SharedKeys.v24464, maskMove57), (EN.Certificate.SharedKeys.v24546, maskMove58), (EN.Certificate.SharedKeys.v24859, maskMove65), (EN.Certificate.SharedKeys.v24906, maskMove60), (EN.Certificate.SharedKeys.v24859, maskMove17), (EN.Certificate.SharedKeys.v24906, maskMove18), (EN.Certificate.SharedKeys.v27292, maskMove66), (EN.Certificate.SharedKeys.v27321, maskMove20), (EN.Certificate.SharedKeys.v27451, maskMove68), (EN.Certificate.SharedKeys.v27529, maskMove42), (EN.Certificate.SharedKeys.v27768, maskMove43), (EN.Certificate.SharedKeys.v27835, maskMove44), (EN.Certificate.SharedKeys.v28454, maskMove21), (EN.Certificate.SharedKeys.v28509, maskMove22), (EN.Certificate.SharedKeys.v29106, maskMove23), (EN.Certificate.SharedKeys.v29172, maskMove24), (EN.Certificate.SharedKeys.v27451, maskMove53), (EN.Certificate.SharedKeys.v27529, maskMove54), (EN.Certificate.SharedKeys.v28454, maskMove55), (EN.Certificate.SharedKeys.v28509, maskMove56), (EN.Certificate.SharedKeys.v27768, maskMove25), (EN.Certificate.SharedKeys.v27835, maskMove26), (EN.Certificate.SharedKeys.v29106, maskMove27), (EN.Certificate.SharedKeys.v29172, maskMove28), (EN.Certificate.SharedKeys.v29671, maskMove45), (EN.Certificate.SharedKeys.v29693, maskMove46), (EN.Certificate.SharedKeys.v29745, maskMove47), (EN.Certificate.SharedKeys.v29811, maskMove48), (EN.Certificate.SharedKeys.v29745, maskMove29), (EN.Certificate.SharedKeys.v29811, maskMove30), (EN.Certificate.SharedKeys.v29852, maskMove31), (EN.Certificate.SharedKeys.v29898, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05744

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
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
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
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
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
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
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
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 4, 3, 1, 0, 5, 6], #[4, 3, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526684
  destination := 6825
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575260
  destination := 44340
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[5, 4, 2, 1, 0, 3], #[4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-9867231) 67108864, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05465, maskMove0), (EN.Certificate.SharedKeys.v16342, maskMove1), (EN.Certificate.SharedKeys.v17126, maskMove2), (EN.Certificate.SharedKeys.v17127, maskMove3), (EN.Certificate.SharedKeys.v18726, maskMove4), (EN.Certificate.SharedKeys.v18241, maskMove5), (EN.Certificate.SharedKeys.v19125, maskMove6), (EN.Certificate.SharedKeys.v22343, maskMove7), (EN.Certificate.SharedKeys.v22985, maskMove8), (EN.Certificate.SharedKeys.v18238, maskMove9), (EN.Certificate.SharedKeys.v22344, maskMove10), (EN.Certificate.SharedKeys.v19127, maskMove11), (EN.Certificate.SharedKeys.v22988, maskMove12), (EN.Certificate.SharedKeys.v25684, maskMove13), (EN.Certificate.SharedKeys.v26191, maskMove14), (EN.Certificate.SharedKeys.v26194, maskMove15), (EN.Certificate.SharedKeys.v27035, maskMove16), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v24907, maskMove18), (EN.Certificate.SharedKeys.v24909, maskMove19), (EN.Certificate.SharedKeys.v27322, maskMove20), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v27836, maskMove22), (EN.Certificate.SharedKeys.v28510, maskMove23), (EN.Certificate.SharedKeys.v29173, maskMove24), (EN.Certificate.SharedKeys.v27533, maskMove25), (EN.Certificate.SharedKeys.v28511, maskMove26), (EN.Certificate.SharedKeys.v27839, maskMove27), (EN.Certificate.SharedKeys.v29174, maskMove28), (EN.Certificate.SharedKeys.v29694, maskMove29), (EN.Certificate.SharedKeys.v29812, maskMove30), (EN.Certificate.SharedKeys.v29813, maskMove31), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (330829) 33554432, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05464, maskMove0), (EN.Certificate.SharedKeys.v16906, maskMove33), (EN.Certificate.SharedKeys.v17126, maskMove2), (EN.Certificate.SharedKeys.v18623, maskMove34), (EN.Certificate.SharedKeys.v18726, maskMove4), (EN.Certificate.SharedKeys.v18975, maskMove35), (EN.Certificate.SharedKeys.v19125, maskMove6), (EN.Certificate.SharedKeys.v22900, maskMove36), (EN.Certificate.SharedKeys.v22985, maskMove8), (EN.Certificate.SharedKeys.v22163, maskMove37), (EN.Certificate.SharedKeys.v22344, maskMove10), (EN.Certificate.SharedKeys.v22902, maskMove38), (EN.Certificate.SharedKeys.v22988, maskMove12), (EN.Certificate.SharedKeys.v26081, maskMove39), (EN.Certificate.SharedKeys.v26191, maskMove14), (EN.Certificate.SharedKeys.v26997, maskMove40), (EN.Certificate.SharedKeys.v27035, maskMove16), (EN.Certificate.SharedKeys.v24861, maskMove41), (EN.Certificate.SharedKeys.v24907, maskMove18), (EN.Certificate.SharedKeys.v27294, maskMove42), (EN.Certificate.SharedKeys.v27322, maskMove20), (EN.Certificate.SharedKeys.v27769, maskMove43), (EN.Certificate.SharedKeys.v27836, maskMove22), (EN.Certificate.SharedKeys.v29107, maskMove44), (EN.Certificate.SharedKeys.v29173, maskMove24), (EN.Certificate.SharedKeys.v28456, maskMove45), (EN.Certificate.SharedKeys.v28511, maskMove26), (EN.Certificate.SharedKeys.v29108, maskMove46), (EN.Certificate.SharedKeys.v29174, maskMove28), (EN.Certificate.SharedKeys.v29746, maskMove47), (EN.Certificate.SharedKeys.v29812, maskMove30), (EN.Certificate.SharedKeys.v29853, maskMove48), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1604403) 67108864, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05463, maskMove0), (EN.Certificate.SharedKeys.v16910, maskMove49), (EN.Certificate.SharedKeys.v17127, maskMove3), (EN.Certificate.SharedKeys.v18623, maskMove34), (EN.Certificate.SharedKeys.v18726, maskMove4), (EN.Certificate.SharedKeys.v22162, maskMove50), (EN.Certificate.SharedKeys.v22343, maskMove7), (EN.Certificate.SharedKeys.v22900, maskMove36), (EN.Certificate.SharedKeys.v22985, maskMove8), (EN.Certificate.SharedKeys.v18976, maskMove51), (EN.Certificate.SharedKeys.v19127, maskMove11), (EN.Certificate.SharedKeys.v22902, maskMove38), (EN.Certificate.SharedKeys.v22988, maskMove12), (EN.Certificate.SharedKeys.v26084, maskMove52), (EN.Certificate.SharedKeys.v26194, maskMove15), (EN.Certificate.SharedKeys.v26997, maskMove40), (EN.Certificate.SharedKeys.v27035, maskMove16), (EN.Certificate.SharedKeys.v24862, maskMove53), (EN.Certificate.SharedKeys.v24909, maskMove19), (EN.Certificate.SharedKeys.v27294, maskMove42), (EN.Certificate.SharedKeys.v27322, maskMove20), (EN.Certificate.SharedKeys.v28455, maskMove54), (EN.Certificate.SharedKeys.v28510, maskMove23), (EN.Certificate.SharedKeys.v29107, maskMove44), (EN.Certificate.SharedKeys.v29173, maskMove24), (EN.Certificate.SharedKeys.v27772, maskMove55), (EN.Certificate.SharedKeys.v27839, maskMove27), (EN.Certificate.SharedKeys.v29108, maskMove46), (EN.Certificate.SharedKeys.v29174, maskMove28), (EN.Certificate.SharedKeys.v29747, maskMove56), (EN.Certificate.SharedKeys.v29813, maskMove31), (EN.Certificate.SharedKeys.v29853, maskMove48), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-15813751) 67108864, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05462, maskMove0), (EN.Certificate.SharedKeys.v17988, maskMove57), (EN.Certificate.SharedKeys.v18241, maskMove5), (EN.Certificate.SharedKeys.v18975, maskMove35), (EN.Certificate.SharedKeys.v19125, maskMove6), (EN.Certificate.SharedKeys.v22162, maskMove50), (EN.Certificate.SharedKeys.v22343, maskMove7), (EN.Certificate.SharedKeys.v22900, maskMove36), (EN.Certificate.SharedKeys.v22985, maskMove8), (EN.Certificate.SharedKeys.v24639, maskMove58), (EN.Certificate.SharedKeys.v25684, maskMove13), (EN.Certificate.SharedKeys.v26081, maskMove39), (EN.Certificate.SharedKeys.v26191, maskMove14), (EN.Certificate.SharedKeys.v26084, maskMove52), (EN.Certificate.SharedKeys.v26194, maskMove15), (EN.Certificate.SharedKeys.v26997, maskMove40), (EN.Certificate.SharedKeys.v27035, maskMove16), (EN.Certificate.SharedKeys.v27452, maskMove59), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v27769, maskMove43), (EN.Certificate.SharedKeys.v27836, maskMove22), (EN.Certificate.SharedKeys.v28455, maskMove54), (EN.Certificate.SharedKeys.v28510, maskMove23), (EN.Certificate.SharedKeys.v29107, maskMove44), (EN.Certificate.SharedKeys.v29173, maskMove24), (EN.Certificate.SharedKeys.v29672, maskMove60), (EN.Certificate.SharedKeys.v29694, maskMove29), (EN.Certificate.SharedKeys.v29746, maskMove47), (EN.Certificate.SharedKeys.v29812, maskMove30), (EN.Certificate.SharedKeys.v29747, maskMove56), (EN.Certificate.SharedKeys.v29813, maskMove31), (EN.Certificate.SharedKeys.v29853, maskMove48), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1281757) 8388608, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05461, maskMove0), (EN.Certificate.SharedKeys.v17982, maskMove61), (EN.Certificate.SharedKeys.v18238, maskMove9), (EN.Certificate.SharedKeys.v22163, maskMove37), (EN.Certificate.SharedKeys.v22344, maskMove10), (EN.Certificate.SharedKeys.v18976, maskMove51), (EN.Certificate.SharedKeys.v19127, maskMove11), (EN.Certificate.SharedKeys.v22902, maskMove38), (EN.Certificate.SharedKeys.v22988, maskMove12), (EN.Certificate.SharedKeys.v24639, maskMove58), (EN.Certificate.SharedKeys.v25684, maskMove13), (EN.Certificate.SharedKeys.v26081, maskMove39), (EN.Certificate.SharedKeys.v26191, maskMove14), (EN.Certificate.SharedKeys.v26084, maskMove52), (EN.Certificate.SharedKeys.v26194, maskMove15), (EN.Certificate.SharedKeys.v26997, maskMove40), (EN.Certificate.SharedKeys.v27035, maskMove16), (EN.Certificate.SharedKeys.v27455, maskMove62), (EN.Certificate.SharedKeys.v27533, maskMove25), (EN.Certificate.SharedKeys.v28456, maskMove45), (EN.Certificate.SharedKeys.v28511, maskMove26), (EN.Certificate.SharedKeys.v27772, maskMove55), (EN.Certificate.SharedKeys.v27839, maskMove27), (EN.Certificate.SharedKeys.v29108, maskMove46), (EN.Certificate.SharedKeys.v29174, maskMove28), (EN.Certificate.SharedKeys.v29672, maskMove60), (EN.Certificate.SharedKeys.v29694, maskMove29), (EN.Certificate.SharedKeys.v29746, maskMove47), (EN.Certificate.SharedKeys.v29812, maskMove30), (EN.Certificate.SharedKeys.v29747, maskMove56), (EN.Certificate.SharedKeys.v29813, maskMove31), (EN.Certificate.SharedKeys.v29853, maskMove48), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-982131) 33554432, #[(⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05460, maskMove0), (EN.Certificate.SharedKeys.v24465, maskMove63), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v24861, maskMove41), (EN.Certificate.SharedKeys.v24907, maskMove18), (EN.Certificate.SharedKeys.v24862, maskMove53), (EN.Certificate.SharedKeys.v24909, maskMove19), (EN.Certificate.SharedKeys.v27294, maskMove42), (EN.Certificate.SharedKeys.v27322, maskMove20), (EN.Certificate.SharedKeys.v27452, maskMove59), (EN.Certificate.SharedKeys.v27530, maskMove21), (EN.Certificate.SharedKeys.v27769, maskMove43), (EN.Certificate.SharedKeys.v27836, maskMove22), (EN.Certificate.SharedKeys.v28455, maskMove54), (EN.Certificate.SharedKeys.v28510, maskMove23), (EN.Certificate.SharedKeys.v29107, maskMove44), (EN.Certificate.SharedKeys.v29173, maskMove24), (EN.Certificate.SharedKeys.v27455, maskMove62), (EN.Certificate.SharedKeys.v27533, maskMove25), (EN.Certificate.SharedKeys.v28456, maskMove45), (EN.Certificate.SharedKeys.v28511, maskMove26), (EN.Certificate.SharedKeys.v27772, maskMove55), (EN.Certificate.SharedKeys.v27839, maskMove27), (EN.Certificate.SharedKeys.v29108, maskMove46), (EN.Certificate.SharedKeys.v29174, maskMove28), (EN.Certificate.SharedKeys.v29672, maskMove60), (EN.Certificate.SharedKeys.v29694, maskMove29), (EN.Certificate.SharedKeys.v29746, maskMove47), (EN.Certificate.SharedKeys.v29812, maskMove30), (EN.Certificate.SharedKeys.v29747, maskMove56), (EN.Certificate.SharedKeys.v29813, maskMove31), (EN.Certificate.SharedKeys.v29853, maskMove48), (EN.Certificate.SharedKeys.v29899, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1486641) 67108864, #[(⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02524, maskMove64), (EN.Certificate.SharedKeys.v05470, maskMove65), (EN.Certificate.SharedKeys.v07568, maskMove66), (EN.Certificate.SharedKeys.v09606, maskMove67), (EN.Certificate.SharedKeys.v10312, maskMove68), (EN.Certificate.SharedKeys.v07568, maskMove69), (EN.Certificate.SharedKeys.v10358, maskMove70), (EN.Certificate.SharedKeys.v12799, maskMove71), (EN.Certificate.SharedKeys.v13524, maskMove72), (EN.Certificate.SharedKeys.v09606, maskMove73), (EN.Certificate.SharedKeys.v12799, maskMove74), (EN.Certificate.SharedKeys.v12820, maskMove75), (EN.Certificate.SharedKeys.v13569, maskMove76), (EN.Certificate.SharedKeys.v10312, maskMove77), (EN.Certificate.SharedKeys.v13524, maskMove78), (EN.Certificate.SharedKeys.v13569, maskMove79), (EN.Certificate.SharedKeys.v14637, maskMove80)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (389681) 67108864, #[(⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02523, maskMove81), (EN.Certificate.SharedKeys.v05414, maskMove0), (EN.Certificate.SharedKeys.v07568, maskMove66), (EN.Certificate.SharedKeys.v07598, maskMove82), (EN.Certificate.SharedKeys.v10312, maskMove68), (EN.Certificate.SharedKeys.v09511, maskMove83), (EN.Certificate.SharedKeys.v10358, maskMove70), (EN.Certificate.SharedKeys.v12751, maskMove84), (EN.Certificate.SharedKeys.v13524, maskMove72), (EN.Certificate.SharedKeys.v09537, maskMove85), (EN.Certificate.SharedKeys.v12799, maskMove74), (EN.Certificate.SharedKeys.v10401, maskMove86), (EN.Certificate.SharedKeys.v13569, maskMove76), (EN.Certificate.SharedKeys.v12751, maskMove87), (EN.Certificate.SharedKeys.v13524, maskMove78), (EN.Certificate.SharedKeys.v13619, maskMove88), (EN.Certificate.SharedKeys.v14637, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (389681) 67108864, #[(⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02523, maskMove81), (EN.Certificate.SharedKeys.v05414, maskMove0), (EN.Certificate.SharedKeys.v07568, maskMove66), (EN.Certificate.SharedKeys.v07598, maskMove82), (EN.Certificate.SharedKeys.v10312, maskMove68), (EN.Certificate.SharedKeys.v09511, maskMove83), (EN.Certificate.SharedKeys.v10358, maskMove70), (EN.Certificate.SharedKeys.v12751, maskMove84), (EN.Certificate.SharedKeys.v13524, maskMove72), (EN.Certificate.SharedKeys.v09537, maskMove85), (EN.Certificate.SharedKeys.v12799, maskMove74), (EN.Certificate.SharedKeys.v10401, maskMove86), (EN.Certificate.SharedKeys.v13569, maskMove76), (EN.Certificate.SharedKeys.v12751, maskMove87), (EN.Certificate.SharedKeys.v13524, maskMove78), (EN.Certificate.SharedKeys.v13619, maskMove88), (EN.Certificate.SharedKeys.v14637, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (104827) 16777216, #[(⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02522, maskMove81), (EN.Certificate.SharedKeys.v05481, maskMove89), (EN.Certificate.SharedKeys.v07598, maskMove82), (EN.Certificate.SharedKeys.v09606, maskMove67), (EN.Certificate.SharedKeys.v10312, maskMove68), (EN.Certificate.SharedKeys.v09537, maskMove90), (EN.Certificate.SharedKeys.v12751, maskMove84), (EN.Certificate.SharedKeys.v12799, maskMove71), (EN.Certificate.SharedKeys.v13524, maskMove72), (EN.Certificate.SharedKeys.v07624, maskMove91), (EN.Certificate.SharedKeys.v10401, maskMove86), (EN.Certificate.SharedKeys.v12820, maskMove75), (EN.Certificate.SharedKeys.v13569, maskMove76), (EN.Certificate.SharedKeys.v10401, maskMove92), (EN.Certificate.SharedKeys.v13619, maskMove88), (EN.Certificate.SharedKeys.v13569, maskMove79), (EN.Certificate.SharedKeys.v14637, maskMove80)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (104827) 16777216, #[(⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02522, maskMove81), (EN.Certificate.SharedKeys.v05481, maskMove89), (EN.Certificate.SharedKeys.v07598, maskMove82), (EN.Certificate.SharedKeys.v09606, maskMove67), (EN.Certificate.SharedKeys.v10312, maskMove68), (EN.Certificate.SharedKeys.v09537, maskMove90), (EN.Certificate.SharedKeys.v12751, maskMove84), (EN.Certificate.SharedKeys.v12799, maskMove71), (EN.Certificate.SharedKeys.v13524, maskMove72), (EN.Certificate.SharedKeys.v07624, maskMove91), (EN.Certificate.SharedKeys.v10401, maskMove86), (EN.Certificate.SharedKeys.v12820, maskMove75), (EN.Certificate.SharedKeys.v13569, maskMove76), (EN.Certificate.SharedKeys.v10401, maskMove92), (EN.Certificate.SharedKeys.v13619, maskMove88), (EN.Certificate.SharedKeys.v13569, maskMove79), (EN.Certificate.SharedKeys.v14637, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3334699) 67108864, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05470, maskMove0), (EN.Certificate.SharedKeys.v16343, maskMove1), (EN.Certificate.SharedKeys.v17128, maskMove2), (EN.Certificate.SharedKeys.v17128, maskMove3), (EN.Certificate.SharedKeys.v18727, maskMove4), (EN.Certificate.SharedKeys.v18249, maskMove5), (EN.Certificate.SharedKeys.v19133, maskMove6), (EN.Certificate.SharedKeys.v22346, maskMove7), (EN.Certificate.SharedKeys.v22995, maskMove8), (EN.Certificate.SharedKeys.v18249, maskMove9), (EN.Certificate.SharedKeys.v22346, maskMove10), (EN.Certificate.SharedKeys.v19133, maskMove11), (EN.Certificate.SharedKeys.v22995, maskMove12), (EN.Certificate.SharedKeys.v25694, maskMove93), (EN.Certificate.SharedKeys.v26201, maskMove14), (EN.Certificate.SharedKeys.v26201, maskMove15), (EN.Certificate.SharedKeys.v27048, maskMove16), (EN.Certificate.SharedKeys.v24555, maskMove17), (EN.Certificate.SharedKeys.v24921, maskMove18), (EN.Certificate.SharedKeys.v24921, maskMove19), (EN.Certificate.SharedKeys.v27332, maskMove20), (EN.Certificate.SharedKeys.v27540, maskMove21), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v28527, maskMove23), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v27540, maskMove25), (EN.Certificate.SharedKeys.v28527, maskMove26), (EN.Certificate.SharedKeys.v27853, maskMove27), (EN.Certificate.SharedKeys.v29197, maskMove28), (EN.Certificate.SharedKeys.v29695, maskMove29), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29814, maskMove31), (EN.Certificate.SharedKeys.v29900, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-587685) 16777216, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05469, maskMove94), (EN.Certificate.SharedKeys.v16896, maskMove33), (EN.Certificate.SharedKeys.v17128, maskMove2), (EN.Certificate.SharedKeys.v18624, maskMove34), (EN.Certificate.SharedKeys.v18727, maskMove4), (EN.Certificate.SharedKeys.v18977, maskMove35), (EN.Certificate.SharedKeys.v19133, maskMove6), (EN.Certificate.SharedKeys.v22903, maskMove36), (EN.Certificate.SharedKeys.v22995, maskMove8), (EN.Certificate.SharedKeys.v22166, maskMove37), (EN.Certificate.SharedKeys.v22346, maskMove10), (EN.Certificate.SharedKeys.v22903, maskMove38), (EN.Certificate.SharedKeys.v22995, maskMove12), (EN.Certificate.SharedKeys.v26091, maskMove39), (EN.Certificate.SharedKeys.v26201, maskMove14), (EN.Certificate.SharedKeys.v27010, maskMove40), (EN.Certificate.SharedKeys.v27048, maskMove16), (EN.Certificate.SharedKeys.v24856, maskMove95), (EN.Certificate.SharedKeys.v24921, maskMove18), (EN.Certificate.SharedKeys.v27296, maskMove42), (EN.Certificate.SharedKeys.v27332, maskMove20), (EN.Certificate.SharedKeys.v27766, maskMove96), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v29131, maskMove44), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v28472, maskMove45), (EN.Certificate.SharedKeys.v28527, maskMove26), (EN.Certificate.SharedKeys.v29131, maskMove46), (EN.Certificate.SharedKeys.v29197, maskMove28), (EN.Certificate.SharedKeys.v29748, maskMove47), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29854, maskMove48), (EN.Certificate.SharedKeys.v29900, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-587685) 16777216, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05469, maskMove94), (EN.Certificate.SharedKeys.v16896, maskMove33), (EN.Certificate.SharedKeys.v17128, maskMove2), (EN.Certificate.SharedKeys.v18624, maskMove34), (EN.Certificate.SharedKeys.v18727, maskMove4), (EN.Certificate.SharedKeys.v18977, maskMove35), (EN.Certificate.SharedKeys.v19133, maskMove6), (EN.Certificate.SharedKeys.v22903, maskMove36), (EN.Certificate.SharedKeys.v22995, maskMove8), (EN.Certificate.SharedKeys.v22166, maskMove37), (EN.Certificate.SharedKeys.v22346, maskMove10), (EN.Certificate.SharedKeys.v22903, maskMove38), (EN.Certificate.SharedKeys.v22995, maskMove12), (EN.Certificate.SharedKeys.v26091, maskMove39), (EN.Certificate.SharedKeys.v26201, maskMove14), (EN.Certificate.SharedKeys.v27010, maskMove40), (EN.Certificate.SharedKeys.v27048, maskMove16), (EN.Certificate.SharedKeys.v24856, maskMove95), (EN.Certificate.SharedKeys.v24921, maskMove18), (EN.Certificate.SharedKeys.v27296, maskMove42), (EN.Certificate.SharedKeys.v27332, maskMove20), (EN.Certificate.SharedKeys.v27766, maskMove96), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v29131, maskMove44), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v28472, maskMove45), (EN.Certificate.SharedKeys.v28527, maskMove26), (EN.Certificate.SharedKeys.v29131, maskMove46), (EN.Certificate.SharedKeys.v29197, maskMove28), (EN.Certificate.SharedKeys.v29748, maskMove47), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29854, maskMove48), (EN.Certificate.SharedKeys.v29900, maskMove32)]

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
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5463745) 67108864, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05468, maskMove94), (EN.Certificate.SharedKeys.v17989, maskMove57), (EN.Certificate.SharedKeys.v18249, maskMove5), (EN.Certificate.SharedKeys.v18977, maskMove35), (EN.Certificate.SharedKeys.v19133, maskMove6), (EN.Certificate.SharedKeys.v22166, maskMove50), (EN.Certificate.SharedKeys.v22346, maskMove7), (EN.Certificate.SharedKeys.v22903, maskMove36), (EN.Certificate.SharedKeys.v22995, maskMove8), (EN.Certificate.SharedKeys.v24647, maskMove97), (EN.Certificate.SharedKeys.v25694, maskMove93), (EN.Certificate.SharedKeys.v26091, maskMove39), (EN.Certificate.SharedKeys.v26201, maskMove14), (EN.Certificate.SharedKeys.v26091, maskMove52), (EN.Certificate.SharedKeys.v26201, maskMove15), (EN.Certificate.SharedKeys.v27010, maskMove40), (EN.Certificate.SharedKeys.v27048, maskMove16), (EN.Certificate.SharedKeys.v27461, maskMove59), (EN.Certificate.SharedKeys.v27540, maskMove21), (EN.Certificate.SharedKeys.v27766, maskMove96), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v28472, maskMove54), (EN.Certificate.SharedKeys.v28527, maskMove23), (EN.Certificate.SharedKeys.v29131, maskMove44), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v29673, maskMove60), (EN.Certificate.SharedKeys.v29695, maskMove29), (EN.Certificate.SharedKeys.v29748, maskMove47), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29748, maskMove56), (EN.Certificate.SharedKeys.v29814, maskMove31), (EN.Certificate.SharedKeys.v29854, maskMove48), (EN.Certificate.SharedKeys.v29900, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-5463745) 67108864, #[(⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05468, maskMove94), (EN.Certificate.SharedKeys.v17989, maskMove57), (EN.Certificate.SharedKeys.v18249, maskMove5), (EN.Certificate.SharedKeys.v18977, maskMove35), (EN.Certificate.SharedKeys.v19133, maskMove6), (EN.Certificate.SharedKeys.v22166, maskMove50), (EN.Certificate.SharedKeys.v22346, maskMove7), (EN.Certificate.SharedKeys.v22903, maskMove36), (EN.Certificate.SharedKeys.v22995, maskMove8), (EN.Certificate.SharedKeys.v24647, maskMove97), (EN.Certificate.SharedKeys.v25694, maskMove93), (EN.Certificate.SharedKeys.v26091, maskMove39), (EN.Certificate.SharedKeys.v26201, maskMove14), (EN.Certificate.SharedKeys.v26091, maskMove52), (EN.Certificate.SharedKeys.v26201, maskMove15), (EN.Certificate.SharedKeys.v27010, maskMove40), (EN.Certificate.SharedKeys.v27048, maskMove16), (EN.Certificate.SharedKeys.v27461, maskMove59), (EN.Certificate.SharedKeys.v27540, maskMove21), (EN.Certificate.SharedKeys.v27766, maskMove96), (EN.Certificate.SharedKeys.v27853, maskMove22), (EN.Certificate.SharedKeys.v28472, maskMove54), (EN.Certificate.SharedKeys.v28527, maskMove23), (EN.Certificate.SharedKeys.v29131, maskMove44), (EN.Certificate.SharedKeys.v29197, maskMove24), (EN.Certificate.SharedKeys.v29673, maskMove60), (EN.Certificate.SharedKeys.v29695, maskMove29), (EN.Certificate.SharedKeys.v29748, maskMove47), (EN.Certificate.SharedKeys.v29814, maskMove30), (EN.Certificate.SharedKeys.v29748, maskMove56), (EN.Certificate.SharedKeys.v29814, maskMove31), (EN.Certificate.SharedKeys.v29854, maskMove48), (EN.Certificate.SharedKeys.v29900, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows05744
end
