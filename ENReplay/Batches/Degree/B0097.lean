module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import ENReplay.Keys.P012
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06208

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
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1601075) 67108864, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05776, maskMove0), (EN.Certificate.SharedKeys.v18160, maskMove1), (EN.Certificate.SharedKeys.v18349, maskMove2), (EN.Certificate.SharedKeys.v19160, maskMove3), (EN.Certificate.SharedKeys.v19307, maskMove4), (EN.Certificate.SharedKeys.v22295, maskMove5), (EN.Certificate.SharedKeys.v22458, maskMove6), (EN.Certificate.SharedKeys.v23038, maskMove7), (EN.Certificate.SharedKeys.v23144, maskMove8), (EN.Certificate.SharedKeys.v25700, maskMove9), (EN.Certificate.SharedKeys.v25730, maskMove10), (EN.Certificate.SharedKeys.v26336, maskMove11), (EN.Certificate.SharedKeys.v26403, maskMove12), (EN.Certificate.SharedKeys.v26350, maskMove13), (EN.Certificate.SharedKeys.v26408, maskMove14), (EN.Certificate.SharedKeys.v27217, maskMove15), (EN.Certificate.SharedKeys.v27268, maskMove16), (EN.Certificate.SharedKeys.v27653, maskMove17), (EN.Certificate.SharedKeys.v27709, maskMove18), (EN.Certificate.SharedKeys.v27985, maskMove19), (EN.Certificate.SharedKeys.v28052, maskMove20), (EN.Certificate.SharedKeys.v28804, maskMove21), (EN.Certificate.SharedKeys.v28882, maskMove22), (EN.Certificate.SharedKeys.v29523, maskMove23), (EN.Certificate.SharedKeys.v29614, maskMove24), (EN.Certificate.SharedKeys.v29839, maskMove25), (EN.Certificate.SharedKeys.v29885, maskMove26), (EN.Certificate.SharedKeys.v30099, maskMove27), (EN.Certificate.SharedKeys.v30190, maskMove28), (EN.Certificate.SharedKeys.v30107, maskMove29), (EN.Certificate.SharedKeys.v30198, maskMove30), (EN.Certificate.SharedKeys.v30257, maskMove31), (EN.Certificate.SharedKeys.v30293, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1311705) 67108864, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05775, maskMove0), (EN.Certificate.SharedKeys.v18184, maskMove33), (EN.Certificate.SharedKeys.v18364, maskMove34), (EN.Certificate.SharedKeys.v22301, maskMove35), (EN.Certificate.SharedKeys.v22464, maskMove36), (EN.Certificate.SharedKeys.v19174, maskMove37), (EN.Certificate.SharedKeys.v19320, maskMove38), (EN.Certificate.SharedKeys.v23044, maskMove39), (EN.Certificate.SharedKeys.v23148, maskMove40), (EN.Certificate.SharedKeys.v25700, maskMove9), (EN.Certificate.SharedKeys.v25730, maskMove10), (EN.Certificate.SharedKeys.v26336, maskMove11), (EN.Certificate.SharedKeys.v26403, maskMove12), (EN.Certificate.SharedKeys.v26350, maskMove13), (EN.Certificate.SharedKeys.v26408, maskMove14), (EN.Certificate.SharedKeys.v27217, maskMove15), (EN.Certificate.SharedKeys.v27268, maskMove16), (EN.Certificate.SharedKeys.v27671, maskMove41), (EN.Certificate.SharedKeys.v27715, maskMove42), (EN.Certificate.SharedKeys.v28811, maskMove43), (EN.Certificate.SharedKeys.v28889, maskMove44), (EN.Certificate.SharedKeys.v28006, maskMove45), (EN.Certificate.SharedKeys.v28059, maskMove46), (EN.Certificate.SharedKeys.v29531, maskMove47), (EN.Certificate.SharedKeys.v29622, maskMove48), (EN.Certificate.SharedKeys.v29839, maskMove25), (EN.Certificate.SharedKeys.v29885, maskMove26), (EN.Certificate.SharedKeys.v30099, maskMove27), (EN.Certificate.SharedKeys.v30190, maskMove28), (EN.Certificate.SharedKeys.v30107, maskMove29), (EN.Certificate.SharedKeys.v30198, maskMove30), (EN.Certificate.SharedKeys.v30257, maskMove31), (EN.Certificate.SharedKeys.v30293, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-87669) 33554432, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05774, maskMove0), (EN.Certificate.SharedKeys.v24534, maskMove49), (EN.Certificate.SharedKeys.v24618, maskMove50), (EN.Certificate.SharedKeys.v24963, maskMove51), (EN.Certificate.SharedKeys.v25041, maskMove52), (EN.Certificate.SharedKeys.v24968, maskMove53), (EN.Certificate.SharedKeys.v25044, maskMove54), (EN.Certificate.SharedKeys.v27359, maskMove55), (EN.Certificate.SharedKeys.v27387, maskMove56), (EN.Certificate.SharedKeys.v27653, maskMove17), (EN.Certificate.SharedKeys.v27709, maskMove18), (EN.Certificate.SharedKeys.v27985, maskMove19), (EN.Certificate.SharedKeys.v28052, maskMove20), (EN.Certificate.SharedKeys.v28804, maskMove21), (EN.Certificate.SharedKeys.v28882, maskMove22), (EN.Certificate.SharedKeys.v29523, maskMove23), (EN.Certificate.SharedKeys.v29614, maskMove24), (EN.Certificate.SharedKeys.v27671, maskMove41), (EN.Certificate.SharedKeys.v27715, maskMove42), (EN.Certificate.SharedKeys.v28811, maskMove43), (EN.Certificate.SharedKeys.v28889, maskMove44), (EN.Certificate.SharedKeys.v28006, maskMove45), (EN.Certificate.SharedKeys.v28059, maskMove46), (EN.Certificate.SharedKeys.v29531, maskMove47), (EN.Certificate.SharedKeys.v29622, maskMove48), (EN.Certificate.SharedKeys.v29839, maskMove25), (EN.Certificate.SharedKeys.v29885, maskMove26), (EN.Certificate.SharedKeys.v30099, maskMove27), (EN.Certificate.SharedKeys.v30190, maskMove28), (EN.Certificate.SharedKeys.v30107, maskMove29), (EN.Certificate.SharedKeys.v30198, maskMove30), (EN.Certificate.SharedKeys.v30257, maskMove31), (EN.Certificate.SharedKeys.v30293, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-716735) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05784, maskMove0), (EN.Certificate.SharedKeys.v16390, maskMove57), (EN.Certificate.SharedKeys.v17225, maskMove58), (EN.Certificate.SharedKeys.v17225, maskMove59), (EN.Certificate.SharedKeys.v18816, maskMove60), (EN.Certificate.SharedKeys.v18365, maskMove61), (EN.Certificate.SharedKeys.v19322, maskMove4), (EN.Certificate.SharedKeys.v22467, maskMove6), (EN.Certificate.SharedKeys.v23151, maskMove8), (EN.Certificate.SharedKeys.v18365, maskMove62), (EN.Certificate.SharedKeys.v22467, maskMove36), (EN.Certificate.SharedKeys.v19322, maskMove38), (EN.Certificate.SharedKeys.v23151, maskMove40), (EN.Certificate.SharedKeys.v25733, maskMove10), (EN.Certificate.SharedKeys.v26410, maskMove12), (EN.Certificate.SharedKeys.v26410, maskMove14), (EN.Certificate.SharedKeys.v27269, maskMove16), (EN.Certificate.SharedKeys.v24608, maskMove50), (EN.Certificate.SharedKeys.v25034, maskMove63), (EN.Certificate.SharedKeys.v25034, maskMove54), (EN.Certificate.SharedKeys.v27382, maskMove64), (EN.Certificate.SharedKeys.v27710, maskMove18), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v28891, maskMove22), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v27710, maskMove65), (EN.Certificate.SharedKeys.v28891, maskMove44), (EN.Certificate.SharedKeys.v28053, maskMove66), (EN.Certificate.SharedKeys.v29624, maskMove48), (EN.Certificate.SharedKeys.v29886, maskMove26), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30200, maskMove30), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1034771) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05783, maskMove67), (EN.Certificate.SharedKeys.v16999, maskMove68), (EN.Certificate.SharedKeys.v17225, maskMove58), (EN.Certificate.SharedKeys.v18696, maskMove69), (EN.Certificate.SharedKeys.v18816, maskMove60), (EN.Certificate.SharedKeys.v19177, maskMove3), (EN.Certificate.SharedKeys.v19322, maskMove4), (EN.Certificate.SharedKeys.v23048, maskMove7), (EN.Certificate.SharedKeys.v23151, maskMove8), (EN.Certificate.SharedKeys.v22305, maskMove35), (EN.Certificate.SharedKeys.v22467, maskMove36), (EN.Certificate.SharedKeys.v23048, maskMove39), (EN.Certificate.SharedKeys.v23151, maskMove40), (EN.Certificate.SharedKeys.v26354, maskMove11), (EN.Certificate.SharedKeys.v26410, maskMove12), (EN.Certificate.SharedKeys.v27218, maskMove15), (EN.Certificate.SharedKeys.v27269, maskMove16), (EN.Certificate.SharedKeys.v24950, maskMove51), (EN.Certificate.SharedKeys.v25034, maskMove63), (EN.Certificate.SharedKeys.v27347, maskMove55), (EN.Certificate.SharedKeys.v27382, maskMove64), (EN.Certificate.SharedKeys.v27995, maskMove19), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v29533, maskMove23), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v28813, maskMove43), (EN.Certificate.SharedKeys.v28891, maskMove44), (EN.Certificate.SharedKeys.v29533, maskMove47), (EN.Certificate.SharedKeys.v29624, maskMove48), (EN.Certificate.SharedKeys.v30109, maskMove27), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30258, maskMove31), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1034771) 67108864, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05783, maskMove67), (EN.Certificate.SharedKeys.v16999, maskMove68), (EN.Certificate.SharedKeys.v17225, maskMove58), (EN.Certificate.SharedKeys.v18696, maskMove69), (EN.Certificate.SharedKeys.v18816, maskMove60), (EN.Certificate.SharedKeys.v19177, maskMove3), (EN.Certificate.SharedKeys.v19322, maskMove4), (EN.Certificate.SharedKeys.v23048, maskMove7), (EN.Certificate.SharedKeys.v23151, maskMove8), (EN.Certificate.SharedKeys.v22305, maskMove35), (EN.Certificate.SharedKeys.v22467, maskMove36), (EN.Certificate.SharedKeys.v23048, maskMove39), (EN.Certificate.SharedKeys.v23151, maskMove40), (EN.Certificate.SharedKeys.v26354, maskMove11), (EN.Certificate.SharedKeys.v26410, maskMove12), (EN.Certificate.SharedKeys.v27218, maskMove15), (EN.Certificate.SharedKeys.v27269, maskMove16), (EN.Certificate.SharedKeys.v24950, maskMove51), (EN.Certificate.SharedKeys.v25034, maskMove63), (EN.Certificate.SharedKeys.v27347, maskMove55), (EN.Certificate.SharedKeys.v27382, maskMove64), (EN.Certificate.SharedKeys.v27995, maskMove19), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v29533, maskMove23), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v28813, maskMove43), (EN.Certificate.SharedKeys.v28891, maskMove44), (EN.Certificate.SharedKeys.v29533, maskMove47), (EN.Certificate.SharedKeys.v29624, maskMove48), (EN.Certificate.SharedKeys.v30109, maskMove27), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30258, maskMove31), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-116571) 16777216, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05782, maskMove67), (EN.Certificate.SharedKeys.v18185, maskMove1), (EN.Certificate.SharedKeys.v18365, maskMove61), (EN.Certificate.SharedKeys.v19177, maskMove3), (EN.Certificate.SharedKeys.v19322, maskMove4), (EN.Certificate.SharedKeys.v22305, maskMove5), (EN.Certificate.SharedKeys.v22467, maskMove6), (EN.Certificate.SharedKeys.v23048, maskMove7), (EN.Certificate.SharedKeys.v23151, maskMove8), (EN.Certificate.SharedKeys.v25713, maskMove9), (EN.Certificate.SharedKeys.v25733, maskMove10), (EN.Certificate.SharedKeys.v26354, maskMove11), (EN.Certificate.SharedKeys.v26410, maskMove12), (EN.Certificate.SharedKeys.v26354, maskMove13), (EN.Certificate.SharedKeys.v26410, maskMove14), (EN.Certificate.SharedKeys.v27218, maskMove15), (EN.Certificate.SharedKeys.v27269, maskMove16), (EN.Certificate.SharedKeys.v27662, maskMove17), (EN.Certificate.SharedKeys.v27710, maskMove18), (EN.Certificate.SharedKeys.v27995, maskMove19), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v28813, maskMove21), (EN.Certificate.SharedKeys.v28891, maskMove22), (EN.Certificate.SharedKeys.v29533, maskMove23), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v29840, maskMove25), (EN.Certificate.SharedKeys.v29886, maskMove26), (EN.Certificate.SharedKeys.v30109, maskMove27), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30109, maskMove29), (EN.Certificate.SharedKeys.v30200, maskMove30), (EN.Certificate.SharedKeys.v30258, maskMove31), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-116571) 16777216, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05782, maskMove67), (EN.Certificate.SharedKeys.v18185, maskMove1), (EN.Certificate.SharedKeys.v18365, maskMove61), (EN.Certificate.SharedKeys.v19177, maskMove3), (EN.Certificate.SharedKeys.v19322, maskMove4), (EN.Certificate.SharedKeys.v22305, maskMove5), (EN.Certificate.SharedKeys.v22467, maskMove6), (EN.Certificate.SharedKeys.v23048, maskMove7), (EN.Certificate.SharedKeys.v23151, maskMove8), (EN.Certificate.SharedKeys.v25713, maskMove9), (EN.Certificate.SharedKeys.v25733, maskMove10), (EN.Certificate.SharedKeys.v26354, maskMove11), (EN.Certificate.SharedKeys.v26410, maskMove12), (EN.Certificate.SharedKeys.v26354, maskMove13), (EN.Certificate.SharedKeys.v26410, maskMove14), (EN.Certificate.SharedKeys.v27218, maskMove15), (EN.Certificate.SharedKeys.v27269, maskMove16), (EN.Certificate.SharedKeys.v27662, maskMove17), (EN.Certificate.SharedKeys.v27710, maskMove18), (EN.Certificate.SharedKeys.v27995, maskMove19), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v28813, maskMove21), (EN.Certificate.SharedKeys.v28891, maskMove22), (EN.Certificate.SharedKeys.v29533, maskMove23), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v29840, maskMove25), (EN.Certificate.SharedKeys.v29886, maskMove26), (EN.Certificate.SharedKeys.v30109, maskMove27), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30109, maskMove29), (EN.Certificate.SharedKeys.v30200, maskMove30), (EN.Certificate.SharedKeys.v30258, maskMove31), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-253875) 33554432, #[(⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05781, maskMove0), (EN.Certificate.SharedKeys.v24525, maskMove49), (EN.Certificate.SharedKeys.v24608, maskMove50), (EN.Certificate.SharedKeys.v24950, maskMove51), (EN.Certificate.SharedKeys.v25034, maskMove63), (EN.Certificate.SharedKeys.v24950, maskMove53), (EN.Certificate.SharedKeys.v25034, maskMove54), (EN.Certificate.SharedKeys.v27347, maskMove55), (EN.Certificate.SharedKeys.v27382, maskMove64), (EN.Certificate.SharedKeys.v27662, maskMove17), (EN.Certificate.SharedKeys.v27710, maskMove18), (EN.Certificate.SharedKeys.v27995, maskMove19), (EN.Certificate.SharedKeys.v28053, maskMove20), (EN.Certificate.SharedKeys.v28813, maskMove21), (EN.Certificate.SharedKeys.v28891, maskMove22), (EN.Certificate.SharedKeys.v29533, maskMove23), (EN.Certificate.SharedKeys.v29624, maskMove24), (EN.Certificate.SharedKeys.v27662, maskMove41), (EN.Certificate.SharedKeys.v27710, maskMove65), (EN.Certificate.SharedKeys.v28813, maskMove43), (EN.Certificate.SharedKeys.v28891, maskMove44), (EN.Certificate.SharedKeys.v27995, maskMove45), (EN.Certificate.SharedKeys.v28053, maskMove66), (EN.Certificate.SharedKeys.v29533, maskMove47), (EN.Certificate.SharedKeys.v29624, maskMove48), (EN.Certificate.SharedKeys.v29840, maskMove25), (EN.Certificate.SharedKeys.v29886, maskMove26), (EN.Certificate.SharedKeys.v30109, maskMove27), (EN.Certificate.SharedKeys.v30200, maskMove28), (EN.Certificate.SharedKeys.v30109, maskMove29), (EN.Certificate.SharedKeys.v30200, maskMove30), (EN.Certificate.SharedKeys.v30258, maskMove31), (EN.Certificate.SharedKeys.v30294, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-184047) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05789, maskMove0), (EN.Certificate.SharedKeys.v16392, maskMove57), (EN.Certificate.SharedKeys.v17226, maskMove58), (EN.Certificate.SharedKeys.v17226, maskMove59), (EN.Certificate.SharedKeys.v18817, maskMove60), (EN.Certificate.SharedKeys.v18366, maskMove61), (EN.Certificate.SharedKeys.v19323, maskMove4), (EN.Certificate.SharedKeys.v22468, maskMove6), (EN.Certificate.SharedKeys.v23152, maskMove8), (EN.Certificate.SharedKeys.v18366, maskMove62), (EN.Certificate.SharedKeys.v22468, maskMove36), (EN.Certificate.SharedKeys.v19323, maskMove38), (EN.Certificate.SharedKeys.v23152, maskMove40), (EN.Certificate.SharedKeys.v25734, maskMove70), (EN.Certificate.SharedKeys.v26412, maskMove12), (EN.Certificate.SharedKeys.v26412, maskMove14), (EN.Certificate.SharedKeys.v27272, maskMove16), (EN.Certificate.SharedKeys.v24611, maskMove50), (EN.Certificate.SharedKeys.v25037, maskMove63), (EN.Certificate.SharedKeys.v25037, maskMove54), (EN.Certificate.SharedKeys.v27384, maskMove64), (EN.Certificate.SharedKeys.v27712, maskMove18), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v28895, maskMove22), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v27712, maskMove65), (EN.Certificate.SharedKeys.v28895, maskMove44), (EN.Certificate.SharedKeys.v28056, maskMove66), (EN.Certificate.SharedKeys.v29629, maskMove48), (EN.Certificate.SharedKeys.v29889, maskMove26), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30205, maskMove30), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-271477) 33554432, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05788, maskMove67), (EN.Certificate.SharedKeys.v17000, maskMove68), (EN.Certificate.SharedKeys.v17226, maskMove58), (EN.Certificate.SharedKeys.v18697, maskMove69), (EN.Certificate.SharedKeys.v18817, maskMove60), (EN.Certificate.SharedKeys.v19178, maskMove3), (EN.Certificate.SharedKeys.v19323, maskMove4), (EN.Certificate.SharedKeys.v23049, maskMove7), (EN.Certificate.SharedKeys.v23152, maskMove8), (EN.Certificate.SharedKeys.v22306, maskMove35), (EN.Certificate.SharedKeys.v22468, maskMove36), (EN.Certificate.SharedKeys.v23049, maskMove39), (EN.Certificate.SharedKeys.v23152, maskMove40), (EN.Certificate.SharedKeys.v26356, maskMove11), (EN.Certificate.SharedKeys.v26412, maskMove12), (EN.Certificate.SharedKeys.v27221, maskMove15), (EN.Certificate.SharedKeys.v27272, maskMove16), (EN.Certificate.SharedKeys.v24953, maskMove51), (EN.Certificate.SharedKeys.v25037, maskMove63), (EN.Certificate.SharedKeys.v27349, maskMove55), (EN.Certificate.SharedKeys.v27384, maskMove64), (EN.Certificate.SharedKeys.v27998, maskMove19), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v29538, maskMove23), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v28817, maskMove43), (EN.Certificate.SharedKeys.v28895, maskMove44), (EN.Certificate.SharedKeys.v29538, maskMove47), (EN.Certificate.SharedKeys.v29629, maskMove48), (EN.Certificate.SharedKeys.v30114, maskMove27), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30260, maskMove31), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-271477) 33554432, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05788, maskMove67), (EN.Certificate.SharedKeys.v17000, maskMove68), (EN.Certificate.SharedKeys.v17226, maskMove58), (EN.Certificate.SharedKeys.v18697, maskMove69), (EN.Certificate.SharedKeys.v18817, maskMove60), (EN.Certificate.SharedKeys.v19178, maskMove3), (EN.Certificate.SharedKeys.v19323, maskMove4), (EN.Certificate.SharedKeys.v23049, maskMove7), (EN.Certificate.SharedKeys.v23152, maskMove8), (EN.Certificate.SharedKeys.v22306, maskMove35), (EN.Certificate.SharedKeys.v22468, maskMove36), (EN.Certificate.SharedKeys.v23049, maskMove39), (EN.Certificate.SharedKeys.v23152, maskMove40), (EN.Certificate.SharedKeys.v26356, maskMove11), (EN.Certificate.SharedKeys.v26412, maskMove12), (EN.Certificate.SharedKeys.v27221, maskMove15), (EN.Certificate.SharedKeys.v27272, maskMove16), (EN.Certificate.SharedKeys.v24953, maskMove51), (EN.Certificate.SharedKeys.v25037, maskMove63), (EN.Certificate.SharedKeys.v27349, maskMove55), (EN.Certificate.SharedKeys.v27384, maskMove64), (EN.Certificate.SharedKeys.v27998, maskMove19), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v29538, maskMove23), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v28817, maskMove43), (EN.Certificate.SharedKeys.v28895, maskMove44), (EN.Certificate.SharedKeys.v29538, maskMove47), (EN.Certificate.SharedKeys.v29629, maskMove48), (EN.Certificate.SharedKeys.v30114, maskMove27), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30260, maskMove31), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3332009) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05787, maskMove67), (EN.Certificate.SharedKeys.v18188, maskMove1), (EN.Certificate.SharedKeys.v18366, maskMove61), (EN.Certificate.SharedKeys.v19178, maskMove3), (EN.Certificate.SharedKeys.v19323, maskMove4), (EN.Certificate.SharedKeys.v22306, maskMove5), (EN.Certificate.SharedKeys.v22468, maskMove6), (EN.Certificate.SharedKeys.v23049, maskMove7), (EN.Certificate.SharedKeys.v23152, maskMove8), (EN.Certificate.SharedKeys.v25716, maskMove9), (EN.Certificate.SharedKeys.v25734, maskMove70), (EN.Certificate.SharedKeys.v26356, maskMove11), (EN.Certificate.SharedKeys.v26412, maskMove12), (EN.Certificate.SharedKeys.v26356, maskMove13), (EN.Certificate.SharedKeys.v26412, maskMove14), (EN.Certificate.SharedKeys.v27221, maskMove15), (EN.Certificate.SharedKeys.v27272, maskMove16), (EN.Certificate.SharedKeys.v27664, maskMove17), (EN.Certificate.SharedKeys.v27712, maskMove18), (EN.Certificate.SharedKeys.v27998, maskMove19), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v28817, maskMove21), (EN.Certificate.SharedKeys.v28895, maskMove22), (EN.Certificate.SharedKeys.v29538, maskMove23), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v29843, maskMove25), (EN.Certificate.SharedKeys.v29889, maskMove26), (EN.Certificate.SharedKeys.v30114, maskMove27), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30114, maskMove29), (EN.Certificate.SharedKeys.v30205, maskMove30), (EN.Certificate.SharedKeys.v30260, maskMove31), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3332009) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05787, maskMove67), (EN.Certificate.SharedKeys.v18188, maskMove1), (EN.Certificate.SharedKeys.v18366, maskMove61), (EN.Certificate.SharedKeys.v19178, maskMove3), (EN.Certificate.SharedKeys.v19323, maskMove4), (EN.Certificate.SharedKeys.v22306, maskMove5), (EN.Certificate.SharedKeys.v22468, maskMove6), (EN.Certificate.SharedKeys.v23049, maskMove7), (EN.Certificate.SharedKeys.v23152, maskMove8), (EN.Certificate.SharedKeys.v25716, maskMove9), (EN.Certificate.SharedKeys.v25734, maskMove70), (EN.Certificate.SharedKeys.v26356, maskMove11), (EN.Certificate.SharedKeys.v26412, maskMove12), (EN.Certificate.SharedKeys.v26356, maskMove13), (EN.Certificate.SharedKeys.v26412, maskMove14), (EN.Certificate.SharedKeys.v27221, maskMove15), (EN.Certificate.SharedKeys.v27272, maskMove16), (EN.Certificate.SharedKeys.v27664, maskMove17), (EN.Certificate.SharedKeys.v27712, maskMove18), (EN.Certificate.SharedKeys.v27998, maskMove19), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v28817, maskMove21), (EN.Certificate.SharedKeys.v28895, maskMove22), (EN.Certificate.SharedKeys.v29538, maskMove23), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v29843, maskMove25), (EN.Certificate.SharedKeys.v29889, maskMove26), (EN.Certificate.SharedKeys.v30114, maskMove27), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30114, maskMove29), (EN.Certificate.SharedKeys.v30205, maskMove30), (EN.Certificate.SharedKeys.v30260, maskMove31), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (154433) 67108864, #[(⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05786, maskMove0), (EN.Certificate.SharedKeys.v24527, maskMove49), (EN.Certificate.SharedKeys.v24611, maskMove50), (EN.Certificate.SharedKeys.v24953, maskMove51), (EN.Certificate.SharedKeys.v25037, maskMove63), (EN.Certificate.SharedKeys.v24953, maskMove53), (EN.Certificate.SharedKeys.v25037, maskMove54), (EN.Certificate.SharedKeys.v27349, maskMove55), (EN.Certificate.SharedKeys.v27384, maskMove64), (EN.Certificate.SharedKeys.v27664, maskMove17), (EN.Certificate.SharedKeys.v27712, maskMove18), (EN.Certificate.SharedKeys.v27998, maskMove19), (EN.Certificate.SharedKeys.v28056, maskMove20), (EN.Certificate.SharedKeys.v28817, maskMove21), (EN.Certificate.SharedKeys.v28895, maskMove22), (EN.Certificate.SharedKeys.v29538, maskMove23), (EN.Certificate.SharedKeys.v29629, maskMove24), (EN.Certificate.SharedKeys.v27664, maskMove41), (EN.Certificate.SharedKeys.v27712, maskMove65), (EN.Certificate.SharedKeys.v28817, maskMove43), (EN.Certificate.SharedKeys.v28895, maskMove44), (EN.Certificate.SharedKeys.v27998, maskMove45), (EN.Certificate.SharedKeys.v28056, maskMove66), (EN.Certificate.SharedKeys.v29538, maskMove47), (EN.Certificate.SharedKeys.v29629, maskMove48), (EN.Certificate.SharedKeys.v29843, maskMove25), (EN.Certificate.SharedKeys.v29889, maskMove26), (EN.Certificate.SharedKeys.v30114, maskMove27), (EN.Certificate.SharedKeys.v30205, maskMove28), (EN.Certificate.SharedKeys.v30114, maskMove29), (EN.Certificate.SharedKeys.v30205, maskMove30), (EN.Certificate.SharedKeys.v30260, maskMove31), (EN.Certificate.SharedKeys.v30296, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1427695) 67108864, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05796, maskMove0), (EN.Certificate.SharedKeys.v16393, maskMove57), (EN.Certificate.SharedKeys.v17227, maskMove58), (EN.Certificate.SharedKeys.v17228, maskMove59), (EN.Certificate.SharedKeys.v18819, maskMove60), (EN.Certificate.SharedKeys.v18367, maskMove61), (EN.Certificate.SharedKeys.v19324, maskMove4), (EN.Certificate.SharedKeys.v22469, maskMove6), (EN.Certificate.SharedKeys.v23153, maskMove8), (EN.Certificate.SharedKeys.v18366, maskMove34), (EN.Certificate.SharedKeys.v22470, maskMove36), (EN.Certificate.SharedKeys.v19325, maskMove38), (EN.Certificate.SharedKeys.v23155, maskMove40), (EN.Certificate.SharedKeys.v25734, maskMove71), (EN.Certificate.SharedKeys.v26413, maskMove12), (EN.Certificate.SharedKeys.v26414, maskMove14), (EN.Certificate.SharedKeys.v27273, maskMove16), (EN.Certificate.SharedKeys.v24612, maskMove50), (EN.Certificate.SharedKeys.v25039, maskMove63), (EN.Certificate.SharedKeys.v25040, maskMove54), (EN.Certificate.SharedKeys.v27386, maskMove64), (EN.Certificate.SharedKeys.v27713, maskMove18), (EN.Certificate.SharedKeys.v28057, maskMove20), (EN.Certificate.SharedKeys.v28896, maskMove22), (EN.Certificate.SharedKeys.v29630, maskMove24), (EN.Certificate.SharedKeys.v27716, maskMove65), (EN.Certificate.SharedKeys.v28897, maskMove44), (EN.Certificate.SharedKeys.v28060, maskMove66), (EN.Certificate.SharedKeys.v29631, maskMove48), (EN.Certificate.SharedKeys.v29890, maskMove26), (EN.Certificate.SharedKeys.v30206, maskMove28), (EN.Certificate.SharedKeys.v30207, maskMove30), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06224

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
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-408227) 16777216, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05795, maskMove0), (EN.Certificate.SharedKeys.v17001, maskMove1), (EN.Certificate.SharedKeys.v17227, maskMove2), (EN.Certificate.SharedKeys.v18699, maskMove3), (EN.Certificate.SharedKeys.v18819, maskMove4), (EN.Certificate.SharedKeys.v19180, maskMove5), (EN.Certificate.SharedKeys.v19324, maskMove6), (EN.Certificate.SharedKeys.v23051, maskMove7), (EN.Certificate.SharedKeys.v23153, maskMove8), (EN.Certificate.SharedKeys.v22308, maskMove9), (EN.Certificate.SharedKeys.v22470, maskMove10), (EN.Certificate.SharedKeys.v23053, maskMove11), (EN.Certificate.SharedKeys.v23155, maskMove12), (EN.Certificate.SharedKeys.v26357, maskMove13), (EN.Certificate.SharedKeys.v26413, maskMove14), (EN.Certificate.SharedKeys.v27222, maskMove15), (EN.Certificate.SharedKeys.v27273, maskMove16), (EN.Certificate.SharedKeys.v24955, maskMove17), (EN.Certificate.SharedKeys.v25039, maskMove18), (EN.Certificate.SharedKeys.v27351, maskMove19), (EN.Certificate.SharedKeys.v27386, maskMove20), (EN.Certificate.SharedKeys.v27999, maskMove21), (EN.Certificate.SharedKeys.v28057, maskMove22), (EN.Certificate.SharedKeys.v29539, maskMove23), (EN.Certificate.SharedKeys.v29630, maskMove24), (EN.Certificate.SharedKeys.v28819, maskMove25), (EN.Certificate.SharedKeys.v28897, maskMove26), (EN.Certificate.SharedKeys.v29540, maskMove27), (EN.Certificate.SharedKeys.v29631, maskMove28), (EN.Certificate.SharedKeys.v30115, maskMove29), (EN.Certificate.SharedKeys.v30206, maskMove30), (EN.Certificate.SharedKeys.v30261, maskMove31), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-487821) 33554432, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05794, maskMove0), (EN.Certificate.SharedKeys.v17003, maskMove33), (EN.Certificate.SharedKeys.v17228, maskMove34), (EN.Certificate.SharedKeys.v18699, maskMove3), (EN.Certificate.SharedKeys.v18819, maskMove4), (EN.Certificate.SharedKeys.v22307, maskMove35), (EN.Certificate.SharedKeys.v22469, maskMove36), (EN.Certificate.SharedKeys.v23051, maskMove7), (EN.Certificate.SharedKeys.v23153, maskMove8), (EN.Certificate.SharedKeys.v19181, maskMove37), (EN.Certificate.SharedKeys.v19325, maskMove38), (EN.Certificate.SharedKeys.v23053, maskMove11), (EN.Certificate.SharedKeys.v23155, maskMove12), (EN.Certificate.SharedKeys.v26360, maskMove39), (EN.Certificate.SharedKeys.v26414, maskMove40), (EN.Certificate.SharedKeys.v27222, maskMove15), (EN.Certificate.SharedKeys.v27273, maskMove16), (EN.Certificate.SharedKeys.v24956, maskMove41), (EN.Certificate.SharedKeys.v25040, maskMove42), (EN.Certificate.SharedKeys.v27351, maskMove19), (EN.Certificate.SharedKeys.v27386, maskMove20), (EN.Certificate.SharedKeys.v28818, maskMove43), (EN.Certificate.SharedKeys.v28896, maskMove44), (EN.Certificate.SharedKeys.v29539, maskMove23), (EN.Certificate.SharedKeys.v29630, maskMove24), (EN.Certificate.SharedKeys.v28002, maskMove45), (EN.Certificate.SharedKeys.v28060, maskMove46), (EN.Certificate.SharedKeys.v29540, maskMove27), (EN.Certificate.SharedKeys.v29631, maskMove28), (EN.Certificate.SharedKeys.v30116, maskMove47), (EN.Certificate.SharedKeys.v30207, maskMove48), (EN.Certificate.SharedKeys.v30261, maskMove31), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2512693) 33554432, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05793, maskMove0), (EN.Certificate.SharedKeys.v18189, maskMove49), (EN.Certificate.SharedKeys.v18367, maskMove50), (EN.Certificate.SharedKeys.v19180, maskMove5), (EN.Certificate.SharedKeys.v19324, maskMove6), (EN.Certificate.SharedKeys.v22307, maskMove35), (EN.Certificate.SharedKeys.v22469, maskMove36), (EN.Certificate.SharedKeys.v23051, maskMove7), (EN.Certificate.SharedKeys.v23153, maskMove8), (EN.Certificate.SharedKeys.v25714, maskMove51), (EN.Certificate.SharedKeys.v25734, maskMove52), (EN.Certificate.SharedKeys.v26357, maskMove13), (EN.Certificate.SharedKeys.v26413, maskMove14), (EN.Certificate.SharedKeys.v26360, maskMove39), (EN.Certificate.SharedKeys.v26414, maskMove40), (EN.Certificate.SharedKeys.v27222, maskMove15), (EN.Certificate.SharedKeys.v27273, maskMove16), (EN.Certificate.SharedKeys.v27665, maskMove53), (EN.Certificate.SharedKeys.v27713, maskMove54), (EN.Certificate.SharedKeys.v27999, maskMove21), (EN.Certificate.SharedKeys.v28057, maskMove22), (EN.Certificate.SharedKeys.v28818, maskMove43), (EN.Certificate.SharedKeys.v28896, maskMove44), (EN.Certificate.SharedKeys.v29539, maskMove23), (EN.Certificate.SharedKeys.v29630, maskMove24), (EN.Certificate.SharedKeys.v29844, maskMove55), (EN.Certificate.SharedKeys.v29890, maskMove56), (EN.Certificate.SharedKeys.v30115, maskMove29), (EN.Certificate.SharedKeys.v30206, maskMove30), (EN.Certificate.SharedKeys.v30116, maskMove47), (EN.Certificate.SharedKeys.v30207, maskMove48), (EN.Certificate.SharedKeys.v30261, maskMove31), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1043467) 33554432, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05792, maskMove0), (EN.Certificate.SharedKeys.v18186, maskMove57), (EN.Certificate.SharedKeys.v18366, maskMove58), (EN.Certificate.SharedKeys.v22308, maskMove9), (EN.Certificate.SharedKeys.v22470, maskMove10), (EN.Certificate.SharedKeys.v19181, maskMove37), (EN.Certificate.SharedKeys.v19325, maskMove38), (EN.Certificate.SharedKeys.v23053, maskMove11), (EN.Certificate.SharedKeys.v23155, maskMove12), (EN.Certificate.SharedKeys.v25714, maskMove51), (EN.Certificate.SharedKeys.v25734, maskMove52), (EN.Certificate.SharedKeys.v26357, maskMove13), (EN.Certificate.SharedKeys.v26413, maskMove14), (EN.Certificate.SharedKeys.v26360, maskMove39), (EN.Certificate.SharedKeys.v26414, maskMove40), (EN.Certificate.SharedKeys.v27222, maskMove15), (EN.Certificate.SharedKeys.v27273, maskMove16), (EN.Certificate.SharedKeys.v27668, maskMove59), (EN.Certificate.SharedKeys.v27716, maskMove60), (EN.Certificate.SharedKeys.v28819, maskMove25), (EN.Certificate.SharedKeys.v28897, maskMove26), (EN.Certificate.SharedKeys.v28002, maskMove45), (EN.Certificate.SharedKeys.v28060, maskMove46), (EN.Certificate.SharedKeys.v29540, maskMove27), (EN.Certificate.SharedKeys.v29631, maskMove28), (EN.Certificate.SharedKeys.v29844, maskMove55), (EN.Certificate.SharedKeys.v29890, maskMove56), (EN.Certificate.SharedKeys.v30115, maskMove29), (EN.Certificate.SharedKeys.v30206, maskMove30), (EN.Certificate.SharedKeys.v30116, maskMove47), (EN.Certificate.SharedKeys.v30207, maskMove48), (EN.Certificate.SharedKeys.v30261, maskMove31), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-181985) 8388608, #[(⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05791, maskMove0), (EN.Certificate.SharedKeys.v24528, maskMove61), (EN.Certificate.SharedKeys.v24612, maskMove62), (EN.Certificate.SharedKeys.v24955, maskMove17), (EN.Certificate.SharedKeys.v25039, maskMove18), (EN.Certificate.SharedKeys.v24956, maskMove41), (EN.Certificate.SharedKeys.v25040, maskMove42), (EN.Certificate.SharedKeys.v27351, maskMove19), (EN.Certificate.SharedKeys.v27386, maskMove20), (EN.Certificate.SharedKeys.v27665, maskMove53), (EN.Certificate.SharedKeys.v27713, maskMove54), (EN.Certificate.SharedKeys.v27999, maskMove21), (EN.Certificate.SharedKeys.v28057, maskMove22), (EN.Certificate.SharedKeys.v28818, maskMove43), (EN.Certificate.SharedKeys.v28896, maskMove44), (EN.Certificate.SharedKeys.v29539, maskMove23), (EN.Certificate.SharedKeys.v29630, maskMove24), (EN.Certificate.SharedKeys.v27668, maskMove59), (EN.Certificate.SharedKeys.v27716, maskMove60), (EN.Certificate.SharedKeys.v28819, maskMove25), (EN.Certificate.SharedKeys.v28897, maskMove26), (EN.Certificate.SharedKeys.v28002, maskMove45), (EN.Certificate.SharedKeys.v28060, maskMove46), (EN.Certificate.SharedKeys.v29540, maskMove27), (EN.Certificate.SharedKeys.v29631, maskMove28), (EN.Certificate.SharedKeys.v29844, maskMove55), (EN.Certificate.SharedKeys.v29890, maskMove56), (EN.Certificate.SharedKeys.v30115, maskMove29), (EN.Certificate.SharedKeys.v30206, maskMove30), (EN.Certificate.SharedKeys.v30116, maskMove47), (EN.Certificate.SharedKeys.v30207, maskMove48), (EN.Certificate.SharedKeys.v30261, maskMove31), (EN.Certificate.SharedKeys.v30297, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-664801) 67108864, #[(⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03033, maskMove63), (EN.Certificate.SharedKeys.v05801, maskMove0), (EN.Certificate.SharedKeys.v08027, maskMove64), (EN.Certificate.SharedKeys.v08027, maskMove65), (EN.Certificate.SharedKeys.v10876, maskMove66), (EN.Certificate.SharedKeys.v10184, maskMove67), (EN.Certificate.SharedKeys.v11427, maskMove68), (EN.Certificate.SharedKeys.v13324, maskMove69), (EN.Certificate.SharedKeys.v14247, maskMove70), (EN.Certificate.SharedKeys.v10184, maskMove71), (EN.Certificate.SharedKeys.v13324, maskMove72), (EN.Certificate.SharedKeys.v11427, maskMove73), (EN.Certificate.SharedKeys.v14247, maskMove74), (EN.Certificate.SharedKeys.v14638, maskMove75), (EN.Certificate.SharedKeys.v15075, maskMove76), (EN.Certificate.SharedKeys.v15075, maskMove77), (EN.Certificate.SharedKeys.v15405, maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-123421) 16777216, #[(⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03032, maskMove63), (EN.Certificate.SharedKeys.v06464, maskMove79), (EN.Certificate.SharedKeys.v08027, maskMove64), (EN.Certificate.SharedKeys.v10219, maskMove80), (EN.Certificate.SharedKeys.v10876, maskMove66), (EN.Certificate.SharedKeys.v10479, maskMove81), (EN.Certificate.SharedKeys.v11427, maskMove68), (EN.Certificate.SharedKeys.v13666, maskMove82), (EN.Certificate.SharedKeys.v14247, maskMove70), (EN.Certificate.SharedKeys.v12675, maskMove83), (EN.Certificate.SharedKeys.v13324, maskMove72), (EN.Certificate.SharedKeys.v13666, maskMove84), (EN.Certificate.SharedKeys.v14247, maskMove74), (EN.Certificate.SharedKeys.v14831, maskMove85), (EN.Certificate.SharedKeys.v15075, maskMove76), (EN.Certificate.SharedKeys.v15243, maskMove86), (EN.Certificate.SharedKeys.v15405, maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-123421) 16777216, #[(⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03032, maskMove63), (EN.Certificate.SharedKeys.v06464, maskMove79), (EN.Certificate.SharedKeys.v08027, maskMove64), (EN.Certificate.SharedKeys.v10219, maskMove80), (EN.Certificate.SharedKeys.v10876, maskMove66), (EN.Certificate.SharedKeys.v10479, maskMove81), (EN.Certificate.SharedKeys.v11427, maskMove68), (EN.Certificate.SharedKeys.v13666, maskMove82), (EN.Certificate.SharedKeys.v14247, maskMove70), (EN.Certificate.SharedKeys.v12675, maskMove83), (EN.Certificate.SharedKeys.v13324, maskMove72), (EN.Certificate.SharedKeys.v13666, maskMove84), (EN.Certificate.SharedKeys.v14247, maskMove74), (EN.Certificate.SharedKeys.v14831, maskMove85), (EN.Certificate.SharedKeys.v15075, maskMove76), (EN.Certificate.SharedKeys.v15243, maskMove86), (EN.Certificate.SharedKeys.v15405, maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-628943) 67108864, #[(⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03031, maskMove63), (EN.Certificate.SharedKeys.v08892, maskMove87), (EN.Certificate.SharedKeys.v10184, maskMove67), (EN.Certificate.SharedKeys.v10479, maskMove81), (EN.Certificate.SharedKeys.v11427, maskMove68), (EN.Certificate.SharedKeys.v12675, maskMove88), (EN.Certificate.SharedKeys.v13324, maskMove69), (EN.Certificate.SharedKeys.v13666, maskMove82), (EN.Certificate.SharedKeys.v14247, maskMove70), (EN.Certificate.SharedKeys.v13621, maskMove89), (EN.Certificate.SharedKeys.v14638, maskMove75), (EN.Certificate.SharedKeys.v14831, maskMove85), (EN.Certificate.SharedKeys.v15075, maskMove76), (EN.Certificate.SharedKeys.v14831, maskMove90), (EN.Certificate.SharedKeys.v15075, maskMove77), (EN.Certificate.SharedKeys.v15243, maskMove86), (EN.Certificate.SharedKeys.v15405, maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-628943) 67108864, #[(⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03031, maskMove63), (EN.Certificate.SharedKeys.v08892, maskMove87), (EN.Certificate.SharedKeys.v10184, maskMove67), (EN.Certificate.SharedKeys.v10479, maskMove81), (EN.Certificate.SharedKeys.v11427, maskMove68), (EN.Certificate.SharedKeys.v12675, maskMove88), (EN.Certificate.SharedKeys.v13324, maskMove69), (EN.Certificate.SharedKeys.v13666, maskMove82), (EN.Certificate.SharedKeys.v14247, maskMove70), (EN.Certificate.SharedKeys.v13621, maskMove89), (EN.Certificate.SharedKeys.v14638, maskMove75), (EN.Certificate.SharedKeys.v14831, maskMove85), (EN.Certificate.SharedKeys.v15075, maskMove76), (EN.Certificate.SharedKeys.v14831, maskMove90), (EN.Certificate.SharedKeys.v15075, maskMove77), (EN.Certificate.SharedKeys.v15243, maskMove86), (EN.Certificate.SharedKeys.v15405, maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-6103) 2097152, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05801, maskMove0), (EN.Certificate.SharedKeys.v16394, maskMove91), (EN.Certificate.SharedKeys.v17229, maskMove2), (EN.Certificate.SharedKeys.v17229, maskMove34), (EN.Certificate.SharedKeys.v18820, maskMove4), (EN.Certificate.SharedKeys.v18368, maskMove50), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v22472, maskMove36), (EN.Certificate.SharedKeys.v23156, maskMove8), (EN.Certificate.SharedKeys.v18368, maskMove92), (EN.Certificate.SharedKeys.v22472, maskMove10), (EN.Certificate.SharedKeys.v19326, maskMove38), (EN.Certificate.SharedKeys.v23156, maskMove12), (EN.Certificate.SharedKeys.v25735, maskMove93), (EN.Certificate.SharedKeys.v26419, maskMove14), (EN.Certificate.SharedKeys.v26419, maskMove40), (EN.Certificate.SharedKeys.v27286, maskMove16), (EN.Certificate.SharedKeys.v24620, maskMove62), (EN.Certificate.SharedKeys.v25046, maskMove18), (EN.Certificate.SharedKeys.v25046, maskMove42), (EN.Certificate.SharedKeys.v27388, maskMove20), (EN.Certificate.SharedKeys.v27717, maskMove54), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v28913, maskMove44), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v27717, maskMove60), (EN.Certificate.SharedKeys.v28913, maskMove26), (EN.Certificate.SharedKeys.v28065, maskMove46), (EN.Certificate.SharedKeys.v29654, maskMove28), (EN.Certificate.SharedKeys.v29900, maskMove56), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30230, maskMove48), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (72471) 8388608, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05800, maskMove94), (EN.Certificate.SharedKeys.v17004, maskMove1), (EN.Certificate.SharedKeys.v17229, maskMove2), (EN.Certificate.SharedKeys.v18700, maskMove3), (EN.Certificate.SharedKeys.v18820, maskMove4), (EN.Certificate.SharedKeys.v19183, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v23055, maskMove7), (EN.Certificate.SharedKeys.v23156, maskMove8), (EN.Certificate.SharedKeys.v22311, maskMove9), (EN.Certificate.SharedKeys.v22472, maskMove10), (EN.Certificate.SharedKeys.v23055, maskMove11), (EN.Certificate.SharedKeys.v23156, maskMove12), (EN.Certificate.SharedKeys.v26367, maskMove13), (EN.Certificate.SharedKeys.v26419, maskMove14), (EN.Certificate.SharedKeys.v27235, maskMove15), (EN.Certificate.SharedKeys.v27286, maskMove16), (EN.Certificate.SharedKeys.v24971, maskMove17), (EN.Certificate.SharedKeys.v25046, maskMove18), (EN.Certificate.SharedKeys.v27361, maskMove19), (EN.Certificate.SharedKeys.v27388, maskMove20), (EN.Certificate.SharedKeys.v28016, maskMove21), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v29563, maskMove23), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v28835, maskMove25), (EN.Certificate.SharedKeys.v28913, maskMove26), (EN.Certificate.SharedKeys.v29563, maskMove27), (EN.Certificate.SharedKeys.v29654, maskMove28), (EN.Certificate.SharedKeys.v30139, maskMove29), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30262, maskMove31), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (72471) 8388608, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05800, maskMove94), (EN.Certificate.SharedKeys.v17004, maskMove1), (EN.Certificate.SharedKeys.v17229, maskMove2), (EN.Certificate.SharedKeys.v18700, maskMove3), (EN.Certificate.SharedKeys.v18820, maskMove4), (EN.Certificate.SharedKeys.v19183, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v23055, maskMove7), (EN.Certificate.SharedKeys.v23156, maskMove8), (EN.Certificate.SharedKeys.v22311, maskMove9), (EN.Certificate.SharedKeys.v22472, maskMove10), (EN.Certificate.SharedKeys.v23055, maskMove11), (EN.Certificate.SharedKeys.v23156, maskMove12), (EN.Certificate.SharedKeys.v26367, maskMove13), (EN.Certificate.SharedKeys.v26419, maskMove14), (EN.Certificate.SharedKeys.v27235, maskMove15), (EN.Certificate.SharedKeys.v27286, maskMove16), (EN.Certificate.SharedKeys.v24971, maskMove17), (EN.Certificate.SharedKeys.v25046, maskMove18), (EN.Certificate.SharedKeys.v27361, maskMove19), (EN.Certificate.SharedKeys.v27388, maskMove20), (EN.Certificate.SharedKeys.v28016, maskMove21), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v29563, maskMove23), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v28835, maskMove25), (EN.Certificate.SharedKeys.v28913, maskMove26), (EN.Certificate.SharedKeys.v29563, maskMove27), (EN.Certificate.SharedKeys.v29654, maskMove28), (EN.Certificate.SharedKeys.v30139, maskMove29), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30262, maskMove31), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (33617) 16777216, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05799, maskMove94), (EN.Certificate.SharedKeys.v18197, maskMove49), (EN.Certificate.SharedKeys.v18368, maskMove50), (EN.Certificate.SharedKeys.v19183, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v22311, maskMove35), (EN.Certificate.SharedKeys.v22472, maskMove36), (EN.Certificate.SharedKeys.v23055, maskMove7), (EN.Certificate.SharedKeys.v23156, maskMove8), (EN.Certificate.SharedKeys.v25725, maskMove95), (EN.Certificate.SharedKeys.v25735, maskMove93), (EN.Certificate.SharedKeys.v26367, maskMove13), (EN.Certificate.SharedKeys.v26419, maskMove14), (EN.Certificate.SharedKeys.v26367, maskMove39), (EN.Certificate.SharedKeys.v26419, maskMove40), (EN.Certificate.SharedKeys.v27235, maskMove15), (EN.Certificate.SharedKeys.v27286, maskMove16), (EN.Certificate.SharedKeys.v27675, maskMove53), (EN.Certificate.SharedKeys.v27717, maskMove54), (EN.Certificate.SharedKeys.v28016, maskMove21), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v28835, maskMove43), (EN.Certificate.SharedKeys.v28913, maskMove44), (EN.Certificate.SharedKeys.v29563, maskMove23), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v29854, maskMove55), (EN.Certificate.SharedKeys.v29900, maskMove56), (EN.Certificate.SharedKeys.v30139, maskMove29), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove47), (EN.Certificate.SharedKeys.v30230, maskMove48), (EN.Certificate.SharedKeys.v30262, maskMove31), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (33617) 16777216, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05799, maskMove94), (EN.Certificate.SharedKeys.v18197, maskMove49), (EN.Certificate.SharedKeys.v18368, maskMove50), (EN.Certificate.SharedKeys.v19183, maskMove5), (EN.Certificate.SharedKeys.v19326, maskMove6), (EN.Certificate.SharedKeys.v22311, maskMove35), (EN.Certificate.SharedKeys.v22472, maskMove36), (EN.Certificate.SharedKeys.v23055, maskMove7), (EN.Certificate.SharedKeys.v23156, maskMove8), (EN.Certificate.SharedKeys.v25725, maskMove95), (EN.Certificate.SharedKeys.v25735, maskMove93), (EN.Certificate.SharedKeys.v26367, maskMove13), (EN.Certificate.SharedKeys.v26419, maskMove14), (EN.Certificate.SharedKeys.v26367, maskMove39), (EN.Certificate.SharedKeys.v26419, maskMove40), (EN.Certificate.SharedKeys.v27235, maskMove15), (EN.Certificate.SharedKeys.v27286, maskMove16), (EN.Certificate.SharedKeys.v27675, maskMove53), (EN.Certificate.SharedKeys.v27717, maskMove54), (EN.Certificate.SharedKeys.v28016, maskMove21), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v28835, maskMove43), (EN.Certificate.SharedKeys.v28913, maskMove44), (EN.Certificate.SharedKeys.v29563, maskMove23), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v29854, maskMove55), (EN.Certificate.SharedKeys.v29900, maskMove56), (EN.Certificate.SharedKeys.v30139, maskMove29), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove47), (EN.Certificate.SharedKeys.v30230, maskMove48), (EN.Certificate.SharedKeys.v30262, maskMove31), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-35635) 16777216, #[(⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05798, maskMove0), (EN.Certificate.SharedKeys.v24536, maskMove61), (EN.Certificate.SharedKeys.v24620, maskMove62), (EN.Certificate.SharedKeys.v24971, maskMove17), (EN.Certificate.SharedKeys.v25046, maskMove18), (EN.Certificate.SharedKeys.v24971, maskMove41), (EN.Certificate.SharedKeys.v25046, maskMove42), (EN.Certificate.SharedKeys.v27361, maskMove19), (EN.Certificate.SharedKeys.v27388, maskMove20), (EN.Certificate.SharedKeys.v27675, maskMove53), (EN.Certificate.SharedKeys.v27717, maskMove54), (EN.Certificate.SharedKeys.v28016, maskMove21), (EN.Certificate.SharedKeys.v28065, maskMove22), (EN.Certificate.SharedKeys.v28835, maskMove43), (EN.Certificate.SharedKeys.v28913, maskMove44), (EN.Certificate.SharedKeys.v29563, maskMove23), (EN.Certificate.SharedKeys.v29654, maskMove24), (EN.Certificate.SharedKeys.v27675, maskMove59), (EN.Certificate.SharedKeys.v27717, maskMove60), (EN.Certificate.SharedKeys.v28835, maskMove25), (EN.Certificate.SharedKeys.v28913, maskMove26), (EN.Certificate.SharedKeys.v28016, maskMove45), (EN.Certificate.SharedKeys.v28065, maskMove46), (EN.Certificate.SharedKeys.v29563, maskMove27), (EN.Certificate.SharedKeys.v29654, maskMove28), (EN.Certificate.SharedKeys.v29854, maskMove55), (EN.Certificate.SharedKeys.v29900, maskMove56), (EN.Certificate.SharedKeys.v30139, maskMove29), (EN.Certificate.SharedKeys.v30230, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove47), (EN.Certificate.SharedKeys.v30230, maskMove48), (EN.Certificate.SharedKeys.v30262, maskMove31), (EN.Certificate.SharedKeys.v30298, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06240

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
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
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
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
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
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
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
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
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
  source := 27567
  destination := 7166
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723775
  destination := 45055
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723743
  destination := 45054
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1153045) 67108864, #[(⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03054, maskMove0), (EN.Certificate.SharedKeys.v05808, maskMove1), (EN.Certificate.SharedKeys.v08034, maskMove2), (EN.Certificate.SharedKeys.v08040, maskMove3), (EN.Certificate.SharedKeys.v10890, maskMove4), (EN.Certificate.SharedKeys.v10191, maskMove5), (EN.Certificate.SharedKeys.v11440, maskMove6), (EN.Certificate.SharedKeys.v13330, maskMove7), (EN.Certificate.SharedKeys.v14260, maskMove8), (EN.Certificate.SharedKeys.v10196, maskMove9), (EN.Certificate.SharedKeys.v13337, maskMove10), (EN.Certificate.SharedKeys.v11447, maskMove11), (EN.Certificate.SharedKeys.v14274, maskMove12), (EN.Certificate.SharedKeys.v14643, maskMove13), (EN.Certificate.SharedKeys.v15082, maskMove14), (EN.Certificate.SharedKeys.v15101, maskMove15), (EN.Certificate.SharedKeys.v15411, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-59611) 67108864, #[(⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03053, maskMove0), (EN.Certificate.SharedKeys.v06471, maskMove17), (EN.Certificate.SharedKeys.v08034, maskMove2), (EN.Certificate.SharedKeys.v10230, maskMove18), (EN.Certificate.SharedKeys.v10890, maskMove4), (EN.Certificate.SharedKeys.v10493, maskMove19), (EN.Certificate.SharedKeys.v11440, maskMove6), (EN.Certificate.SharedKeys.v13680, maskMove20), (EN.Certificate.SharedKeys.v14260, maskMove8), (EN.Certificate.SharedKeys.v12604, maskMove21), (EN.Certificate.SharedKeys.v13337, maskMove10), (EN.Certificate.SharedKeys.v13706, maskMove22), (EN.Certificate.SharedKeys.v14274, maskMove12), (EN.Certificate.SharedKeys.v14792, maskMove23), (EN.Certificate.SharedKeys.v15082, maskMove14), (EN.Certificate.SharedKeys.v15249, maskMove24), (EN.Certificate.SharedKeys.v15411, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-326255) 33554432, #[(⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03052, maskMove0), (EN.Certificate.SharedKeys.v06506, maskMove25), (EN.Certificate.SharedKeys.v08040, maskMove3), (EN.Certificate.SharedKeys.v10230, maskMove18), (EN.Certificate.SharedKeys.v10890, maskMove4), (EN.Certificate.SharedKeys.v12707, maskMove26), (EN.Certificate.SharedKeys.v13330, maskMove7), (EN.Certificate.SharedKeys.v13680, maskMove20), (EN.Certificate.SharedKeys.v14260, maskMove8), (EN.Certificate.SharedKeys.v10521, maskMove27), (EN.Certificate.SharedKeys.v11447, maskMove11), (EN.Certificate.SharedKeys.v13706, maskMove22), (EN.Certificate.SharedKeys.v14274, maskMove12), (EN.Certificate.SharedKeys.v14849, maskMove28), (EN.Certificate.SharedKeys.v15101, maskMove15), (EN.Certificate.SharedKeys.v15249, maskMove24), (EN.Certificate.SharedKeys.v15411, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2766973) 67108864, #[(⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03051, maskMove0), (EN.Certificate.SharedKeys.v08899, maskMove29), (EN.Certificate.SharedKeys.v10191, maskMove5), (EN.Certificate.SharedKeys.v10493, maskMove19), (EN.Certificate.SharedKeys.v11440, maskMove6), (EN.Certificate.SharedKeys.v12707, maskMove26), (EN.Certificate.SharedKeys.v13330, maskMove7), (EN.Certificate.SharedKeys.v13680, maskMove20), (EN.Certificate.SharedKeys.v14260, maskMove8), (EN.Certificate.SharedKeys.v13563, maskMove30), (EN.Certificate.SharedKeys.v14643, maskMove13), (EN.Certificate.SharedKeys.v14792, maskMove23), (EN.Certificate.SharedKeys.v15082, maskMove14), (EN.Certificate.SharedKeys.v14849, maskMove28), (EN.Certificate.SharedKeys.v15101, maskMove15), (EN.Certificate.SharedKeys.v15249, maskMove24), (EN.Certificate.SharedKeys.v15411, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-123261) 8388608, #[(⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03050, maskMove0), (EN.Certificate.SharedKeys.v08752, maskMove31), (EN.Certificate.SharedKeys.v10196, maskMove9), (EN.Certificate.SharedKeys.v12604, maskMove21), (EN.Certificate.SharedKeys.v13337, maskMove10), (EN.Certificate.SharedKeys.v10521, maskMove27), (EN.Certificate.SharedKeys.v11447, maskMove11), (EN.Certificate.SharedKeys.v13706, maskMove22), (EN.Certificate.SharedKeys.v14274, maskMove12), (EN.Certificate.SharedKeys.v13563, maskMove30), (EN.Certificate.SharedKeys.v14643, maskMove13), (EN.Certificate.SharedKeys.v14792, maskMove23), (EN.Certificate.SharedKeys.v15082, maskMove14), (EN.Certificate.SharedKeys.v14849, maskMove28), (EN.Certificate.SharedKeys.v15101, maskMove15), (EN.Certificate.SharedKeys.v15249, maskMove24), (EN.Certificate.SharedKeys.v15411, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-552095) 67108864, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05808, maskMove1), (EN.Certificate.SharedKeys.v16395, maskMove32), (EN.Certificate.SharedKeys.v17230, maskMove33), (EN.Certificate.SharedKeys.v17231, maskMove34), (EN.Certificate.SharedKeys.v18822, maskMove35), (EN.Certificate.SharedKeys.v18369, maskMove36), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v22473, maskMove38), (EN.Certificate.SharedKeys.v23158, maskMove39), (EN.Certificate.SharedKeys.v18370, maskMove40), (EN.Certificate.SharedKeys.v22474, maskMove41), (EN.Certificate.SharedKeys.v19329, maskMove42), (EN.Certificate.SharedKeys.v23160, maskMove43), (EN.Certificate.SharedKeys.v25736, maskMove44), (EN.Certificate.SharedKeys.v26420, maskMove45), (EN.Certificate.SharedKeys.v26423, maskMove46), (EN.Certificate.SharedKeys.v27287, maskMove47), (EN.Certificate.SharedKeys.v24621, maskMove48), (EN.Certificate.SharedKeys.v25048, maskMove49), (EN.Certificate.SharedKeys.v25049, maskMove50), (EN.Certificate.SharedKeys.v27390, maskMove51), (EN.Certificate.SharedKeys.v27718, maskMove52), (EN.Certificate.SharedKeys.v28066, maskMove53), (EN.Certificate.SharedKeys.v28914, maskMove54), (EN.Certificate.SharedKeys.v29655, maskMove55), (EN.Certificate.SharedKeys.v27721, maskMove56), (EN.Certificate.SharedKeys.v28915, maskMove57), (EN.Certificate.SharedKeys.v28069, maskMove58), (EN.Certificate.SharedKeys.v29656, maskMove59), (EN.Certificate.SharedKeys.v29901, maskMove60), (EN.Certificate.SharedKeys.v30231, maskMove61), (EN.Certificate.SharedKeys.v30232, maskMove62), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (675405) 67108864, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05807, maskMove1), (EN.Certificate.SharedKeys.v17005, maskMove64), (EN.Certificate.SharedKeys.v17230, maskMove33), (EN.Certificate.SharedKeys.v18702, maskMove65), (EN.Certificate.SharedKeys.v18822, maskMove35), (EN.Certificate.SharedKeys.v19185, maskMove66), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v23057, maskMove67), (EN.Certificate.SharedKeys.v23158, maskMove39), (EN.Certificate.SharedKeys.v22313, maskMove68), (EN.Certificate.SharedKeys.v22474, maskMove41), (EN.Certificate.SharedKeys.v23059, maskMove69), (EN.Certificate.SharedKeys.v23160, maskMove43), (EN.Certificate.SharedKeys.v26368, maskMove70), (EN.Certificate.SharedKeys.v26420, maskMove45), (EN.Certificate.SharedKeys.v27236, maskMove71), (EN.Certificate.SharedKeys.v27287, maskMove47), (EN.Certificate.SharedKeys.v24973, maskMove72), (EN.Certificate.SharedKeys.v25048, maskMove49), (EN.Certificate.SharedKeys.v27363, maskMove73), (EN.Certificate.SharedKeys.v27390, maskMove51), (EN.Certificate.SharedKeys.v28017, maskMove74), (EN.Certificate.SharedKeys.v28066, maskMove53), (EN.Certificate.SharedKeys.v29564, maskMove75), (EN.Certificate.SharedKeys.v29655, maskMove55), (EN.Certificate.SharedKeys.v28837, maskMove76), (EN.Certificate.SharedKeys.v28915, maskMove57), (EN.Certificate.SharedKeys.v29565, maskMove77), (EN.Certificate.SharedKeys.v29656, maskMove59), (EN.Certificate.SharedKeys.v30140, maskMove78), (EN.Certificate.SharedKeys.v30231, maskMove61), (EN.Certificate.SharedKeys.v30263, maskMove79), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-616847) 67108864, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05806, maskMove1), (EN.Certificate.SharedKeys.v17007, maskMove80), (EN.Certificate.SharedKeys.v17231, maskMove34), (EN.Certificate.SharedKeys.v18702, maskMove65), (EN.Certificate.SharedKeys.v18822, maskMove35), (EN.Certificate.SharedKeys.v22312, maskMove81), (EN.Certificate.SharedKeys.v22473, maskMove38), (EN.Certificate.SharedKeys.v23057, maskMove67), (EN.Certificate.SharedKeys.v23158, maskMove39), (EN.Certificate.SharedKeys.v19186, maskMove82), (EN.Certificate.SharedKeys.v19329, maskMove42), (EN.Certificate.SharedKeys.v23059, maskMove69), (EN.Certificate.SharedKeys.v23160, maskMove43), (EN.Certificate.SharedKeys.v26371, maskMove83), (EN.Certificate.SharedKeys.v26423, maskMove46), (EN.Certificate.SharedKeys.v27236, maskMove71), (EN.Certificate.SharedKeys.v27287, maskMove47), (EN.Certificate.SharedKeys.v24974, maskMove84), (EN.Certificate.SharedKeys.v25049, maskMove50), (EN.Certificate.SharedKeys.v27363, maskMove73), (EN.Certificate.SharedKeys.v27390, maskMove51), (EN.Certificate.SharedKeys.v28836, maskMove85), (EN.Certificate.SharedKeys.v28914, maskMove54), (EN.Certificate.SharedKeys.v29564, maskMove75), (EN.Certificate.SharedKeys.v29655, maskMove55), (EN.Certificate.SharedKeys.v28020, maskMove86), (EN.Certificate.SharedKeys.v28069, maskMove58), (EN.Certificate.SharedKeys.v29565, maskMove77), (EN.Certificate.SharedKeys.v29656, maskMove59), (EN.Certificate.SharedKeys.v30141, maskMove87), (EN.Certificate.SharedKeys.v30232, maskMove62), (EN.Certificate.SharedKeys.v30263, maskMove79), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-106421) 67108864, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05805, maskMove1), (EN.Certificate.SharedKeys.v18198, maskMove88), (EN.Certificate.SharedKeys.v18369, maskMove36), (EN.Certificate.SharedKeys.v19185, maskMove66), (EN.Certificate.SharedKeys.v19328, maskMove37), (EN.Certificate.SharedKeys.v22312, maskMove81), (EN.Certificate.SharedKeys.v22473, maskMove38), (EN.Certificate.SharedKeys.v23057, maskMove67), (EN.Certificate.SharedKeys.v23158, maskMove39), (EN.Certificate.SharedKeys.v25721, maskMove89), (EN.Certificate.SharedKeys.v25736, maskMove44), (EN.Certificate.SharedKeys.v26368, maskMove70), (EN.Certificate.SharedKeys.v26420, maskMove45), (EN.Certificate.SharedKeys.v26371, maskMove83), (EN.Certificate.SharedKeys.v26423, maskMove46), (EN.Certificate.SharedKeys.v27236, maskMove71), (EN.Certificate.SharedKeys.v27287, maskMove47), (EN.Certificate.SharedKeys.v27676, maskMove90), (EN.Certificate.SharedKeys.v27718, maskMove52), (EN.Certificate.SharedKeys.v28017, maskMove74), (EN.Certificate.SharedKeys.v28066, maskMove53), (EN.Certificate.SharedKeys.v28836, maskMove85), (EN.Certificate.SharedKeys.v28914, maskMove54), (EN.Certificate.SharedKeys.v29564, maskMove75), (EN.Certificate.SharedKeys.v29655, maskMove55), (EN.Certificate.SharedKeys.v29855, maskMove91), (EN.Certificate.SharedKeys.v29901, maskMove60), (EN.Certificate.SharedKeys.v30140, maskMove78), (EN.Certificate.SharedKeys.v30231, maskMove61), (EN.Certificate.SharedKeys.v30141, maskMove87), (EN.Certificate.SharedKeys.v30232, maskMove62), (EN.Certificate.SharedKeys.v30263, maskMove79), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (201885) 33554432, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05804, maskMove1), (EN.Certificate.SharedKeys.v18192, maskMove92), (EN.Certificate.SharedKeys.v18370, maskMove40), (EN.Certificate.SharedKeys.v22313, maskMove68), (EN.Certificate.SharedKeys.v22474, maskMove41), (EN.Certificate.SharedKeys.v19186, maskMove82), (EN.Certificate.SharedKeys.v19329, maskMove42), (EN.Certificate.SharedKeys.v23059, maskMove69), (EN.Certificate.SharedKeys.v23160, maskMove43), (EN.Certificate.SharedKeys.v25721, maskMove89), (EN.Certificate.SharedKeys.v25736, maskMove44), (EN.Certificate.SharedKeys.v26368, maskMove70), (EN.Certificate.SharedKeys.v26420, maskMove45), (EN.Certificate.SharedKeys.v26371, maskMove83), (EN.Certificate.SharedKeys.v26423, maskMove46), (EN.Certificate.SharedKeys.v27236, maskMove71), (EN.Certificate.SharedKeys.v27287, maskMove47), (EN.Certificate.SharedKeys.v27679, maskMove93), (EN.Certificate.SharedKeys.v27721, maskMove56), (EN.Certificate.SharedKeys.v28837, maskMove76), (EN.Certificate.SharedKeys.v28915, maskMove57), (EN.Certificate.SharedKeys.v28020, maskMove86), (EN.Certificate.SharedKeys.v28069, maskMove58), (EN.Certificate.SharedKeys.v29565, maskMove77), (EN.Certificate.SharedKeys.v29656, maskMove59), (EN.Certificate.SharedKeys.v29855, maskMove91), (EN.Certificate.SharedKeys.v29901, maskMove60), (EN.Certificate.SharedKeys.v30140, maskMove78), (EN.Certificate.SharedKeys.v30231, maskMove61), (EN.Certificate.SharedKeys.v30141, maskMove87), (EN.Certificate.SharedKeys.v30232, maskMove62), (EN.Certificate.SharedKeys.v30263, maskMove79), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-246107) 16777216, #[(⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05803, maskMove1), (EN.Certificate.SharedKeys.v24537, maskMove94), (EN.Certificate.SharedKeys.v24621, maskMove48), (EN.Certificate.SharedKeys.v24973, maskMove72), (EN.Certificate.SharedKeys.v25048, maskMove49), (EN.Certificate.SharedKeys.v24974, maskMove84), (EN.Certificate.SharedKeys.v25049, maskMove50), (EN.Certificate.SharedKeys.v27363, maskMove73), (EN.Certificate.SharedKeys.v27390, maskMove51), (EN.Certificate.SharedKeys.v27676, maskMove90), (EN.Certificate.SharedKeys.v27718, maskMove52), (EN.Certificate.SharedKeys.v28017, maskMove74), (EN.Certificate.SharedKeys.v28066, maskMove53), (EN.Certificate.SharedKeys.v28836, maskMove85), (EN.Certificate.SharedKeys.v28914, maskMove54), (EN.Certificate.SharedKeys.v29564, maskMove75), (EN.Certificate.SharedKeys.v29655, maskMove55), (EN.Certificate.SharedKeys.v27679, maskMove93), (EN.Certificate.SharedKeys.v27721, maskMove56), (EN.Certificate.SharedKeys.v28837, maskMove76), (EN.Certificate.SharedKeys.v28915, maskMove57), (EN.Certificate.SharedKeys.v28020, maskMove86), (EN.Certificate.SharedKeys.v28069, maskMove58), (EN.Certificate.SharedKeys.v29565, maskMove77), (EN.Certificate.SharedKeys.v29656, maskMove59), (EN.Certificate.SharedKeys.v29855, maskMove91), (EN.Certificate.SharedKeys.v29901, maskMove60), (EN.Certificate.SharedKeys.v30140, maskMove78), (EN.Certificate.SharedKeys.v30231, maskMove61), (EN.Certificate.SharedKeys.v30141, maskMove87), (EN.Certificate.SharedKeys.v30232, maskMove62), (EN.Certificate.SharedKeys.v30263, maskMove79), (EN.Certificate.SharedKeys.v30299, maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-391089) 67108864, #[(⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03075, maskMove0), (EN.Certificate.SharedKeys.v05815, maskMove1), (EN.Certificate.SharedKeys.v08047, maskMove2), (EN.Certificate.SharedKeys.v08066, maskMove3), (EN.Certificate.SharedKeys.v10923, maskMove4), (EN.Certificate.SharedKeys.v10210, maskMove5), (EN.Certificate.SharedKeys.v11460, maskMove6), (EN.Certificate.SharedKeys.v13349, maskMove7), (EN.Certificate.SharedKeys.v14287, maskMove8), (EN.Certificate.SharedKeys.v10184, maskMove95), (EN.Certificate.SharedKeys.v13369, maskMove10), (EN.Certificate.SharedKeys.v11474, maskMove11), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14638, maskMove96), (EN.Certificate.SharedKeys.v15108, maskMove14), (EN.Certificate.SharedKeys.v15125, maskMove15), (EN.Certificate.SharedKeys.v15417, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-194211) 33554432, #[(⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03074, maskMove0), (EN.Certificate.SharedKeys.v06513, maskMove17), (EN.Certificate.SharedKeys.v08047, maskMove2), (EN.Certificate.SharedKeys.v10251, maskMove18), (EN.Certificate.SharedKeys.v10923, maskMove4), (EN.Certificate.SharedKeys.v10584, maskMove19), (EN.Certificate.SharedKeys.v11460, maskMove6), (EN.Certificate.SharedKeys.v13774, maskMove20), (EN.Certificate.SharedKeys.v14287, maskMove8), (EN.Certificate.SharedKeys.v12590, maskMove21), (EN.Certificate.SharedKeys.v13369, maskMove10), (EN.Certificate.SharedKeys.v13807, maskMove22), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14785, maskMove23), (EN.Certificate.SharedKeys.v15108, maskMove14), (EN.Certificate.SharedKeys.v15255, maskMove24), (EN.Certificate.SharedKeys.v15417, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-519547) 67108864, #[(⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03073, maskMove0), (EN.Certificate.SharedKeys.v06653, maskMove25), (EN.Certificate.SharedKeys.v08066, maskMove3), (EN.Certificate.SharedKeys.v10251, maskMove18), (EN.Certificate.SharedKeys.v10923, maskMove4), (EN.Certificate.SharedKeys.v12741, maskMove97), (EN.Certificate.SharedKeys.v13349, maskMove7), (EN.Certificate.SharedKeys.v13774, maskMove20), (EN.Certificate.SharedKeys.v14287, maskMove8), (EN.Certificate.SharedKeys.v10710, maskMove27), (EN.Certificate.SharedKeys.v11474, maskMove11), (EN.Certificate.SharedKeys.v13807, maskMove22), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14874, maskMove28), (EN.Certificate.SharedKeys.v15125, maskMove15), (EN.Certificate.SharedKeys.v15255, maskMove24), (EN.Certificate.SharedKeys.v15417, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-144841) 33554432, #[(⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03072, maskMove0), (EN.Certificate.SharedKeys.v08906, maskMove29), (EN.Certificate.SharedKeys.v10210, maskMove5), (EN.Certificate.SharedKeys.v10584, maskMove19), (EN.Certificate.SharedKeys.v11460, maskMove6), (EN.Certificate.SharedKeys.v12741, maskMove97), (EN.Certificate.SharedKeys.v13349, maskMove7), (EN.Certificate.SharedKeys.v13774, maskMove20), (EN.Certificate.SharedKeys.v14287, maskMove8), (EN.Certificate.SharedKeys.v13523, maskMove30), (EN.Certificate.SharedKeys.v14638, maskMove96), (EN.Certificate.SharedKeys.v14785, maskMove23), (EN.Certificate.SharedKeys.v15108, maskMove14), (EN.Certificate.SharedKeys.v14874, maskMove28), (EN.Certificate.SharedKeys.v15125, maskMove15), (EN.Certificate.SharedKeys.v15255, maskMove24), (EN.Certificate.SharedKeys.v15417, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-197929) 67108864, #[(⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03071, maskMove0), (EN.Certificate.SharedKeys.v08717, maskMove31), (EN.Certificate.SharedKeys.v10184, maskMove95), (EN.Certificate.SharedKeys.v12590, maskMove21), (EN.Certificate.SharedKeys.v13369, maskMove10), (EN.Certificate.SharedKeys.v10710, maskMove27), (EN.Certificate.SharedKeys.v11474, maskMove11), (EN.Certificate.SharedKeys.v13807, maskMove22), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v13523, maskMove30), (EN.Certificate.SharedKeys.v14638, maskMove96), (EN.Certificate.SharedKeys.v14785, maskMove23), (EN.Certificate.SharedKeys.v15108, maskMove14), (EN.Certificate.SharedKeys.v14874, maskMove28), (EN.Certificate.SharedKeys.v15125, maskMove15), (EN.Certificate.SharedKeys.v15255, maskMove24), (EN.Certificate.SharedKeys.v15417, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06256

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
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723743
  destination := 45054
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-637513) 67108864, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05815, maskMove0), (EN.Certificate.SharedKeys.v16396, maskMove1), (EN.Certificate.SharedKeys.v17232, maskMove2), (EN.Certificate.SharedKeys.v17235, maskMove3), (EN.Certificate.SharedKeys.v18827, maskMove4), (EN.Certificate.SharedKeys.v18372, maskMove5), (EN.Certificate.SharedKeys.v19331, maskMove6), (EN.Certificate.SharedKeys.v22476, maskMove7), (EN.Certificate.SharedKeys.v23162, maskMove8), (EN.Certificate.SharedKeys.v18368, maskMove9), (EN.Certificate.SharedKeys.v22479, maskMove10), (EN.Certificate.SharedKeys.v19333, maskMove11), (EN.Certificate.SharedKeys.v23167, maskMove12), (EN.Certificate.SharedKeys.v25735, maskMove13), (EN.Certificate.SharedKeys.v26424, maskMove14), (EN.Certificate.SharedKeys.v26427, maskMove15), (EN.Certificate.SharedKeys.v27288, maskMove16), (EN.Certificate.SharedKeys.v24623, maskMove17), (EN.Certificate.SharedKeys.v25051, maskMove18), (EN.Certificate.SharedKeys.v25053, maskMove19), (EN.Certificate.SharedKeys.v27392, maskMove20), (EN.Certificate.SharedKeys.v27722, maskMove21), (EN.Certificate.SharedKeys.v28070, maskMove22), (EN.Certificate.SharedKeys.v28916, maskMove23), (EN.Certificate.SharedKeys.v29657, maskMove24), (EN.Certificate.SharedKeys.v27725, maskMove25), (EN.Certificate.SharedKeys.v28918, maskMove26), (EN.Certificate.SharedKeys.v28073, maskMove27), (EN.Certificate.SharedKeys.v29659, maskMove28), (EN.Certificate.SharedKeys.v29902, maskMove29), (EN.Certificate.SharedKeys.v30233, maskMove30), (EN.Certificate.SharedKeys.v30235, maskMove31), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (174063) 16777216, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05814, maskMove0), (EN.Certificate.SharedKeys.v17008, maskMove33), (EN.Certificate.SharedKeys.v17232, maskMove2), (EN.Certificate.SharedKeys.v18707, maskMove34), (EN.Certificate.SharedKeys.v18827, maskMove4), (EN.Certificate.SharedKeys.v19192, maskMove35), (EN.Certificate.SharedKeys.v19331, maskMove6), (EN.Certificate.SharedKeys.v23066, maskMove36), (EN.Certificate.SharedKeys.v23162, maskMove8), (EN.Certificate.SharedKeys.v22320, maskMove37), (EN.Certificate.SharedKeys.v22479, maskMove10), (EN.Certificate.SharedKeys.v23073, maskMove38), (EN.Certificate.SharedKeys.v23167, maskMove12), (EN.Certificate.SharedKeys.v26372, maskMove39), (EN.Certificate.SharedKeys.v26424, maskMove14), (EN.Certificate.SharedKeys.v27237, maskMove40), (EN.Certificate.SharedKeys.v27288, maskMove16), (EN.Certificate.SharedKeys.v24980, maskMove41), (EN.Certificate.SharedKeys.v25051, maskMove18), (EN.Certificate.SharedKeys.v27370, maskMove42), (EN.Certificate.SharedKeys.v27392, maskMove20), (EN.Certificate.SharedKeys.v28021, maskMove43), (EN.Certificate.SharedKeys.v28070, maskMove22), (EN.Certificate.SharedKeys.v29566, maskMove44), (EN.Certificate.SharedKeys.v29657, maskMove24), (EN.Certificate.SharedKeys.v28840, maskMove45), (EN.Certificate.SharedKeys.v28918, maskMove26), (EN.Certificate.SharedKeys.v29568, maskMove46), (EN.Certificate.SharedKeys.v29659, maskMove28), (EN.Certificate.SharedKeys.v30142, maskMove47), (EN.Certificate.SharedKeys.v30233, maskMove30), (EN.Certificate.SharedKeys.v30264, maskMove48), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (424255) 67108864, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05813, maskMove0), (EN.Certificate.SharedKeys.v17013, maskMove49), (EN.Certificate.SharedKeys.v17235, maskMove3), (EN.Certificate.SharedKeys.v18707, maskMove34), (EN.Certificate.SharedKeys.v18827, maskMove4), (EN.Certificate.SharedKeys.v22316, maskMove50), (EN.Certificate.SharedKeys.v22476, maskMove7), (EN.Certificate.SharedKeys.v23066, maskMove36), (EN.Certificate.SharedKeys.v23162, maskMove8), (EN.Certificate.SharedKeys.v19195, maskMove51), (EN.Certificate.SharedKeys.v19333, maskMove11), (EN.Certificate.SharedKeys.v23073, maskMove38), (EN.Certificate.SharedKeys.v23167, maskMove12), (EN.Certificate.SharedKeys.v26381, maskMove52), (EN.Certificate.SharedKeys.v26427, maskMove15), (EN.Certificate.SharedKeys.v27237, maskMove40), (EN.Certificate.SharedKeys.v27288, maskMove16), (EN.Certificate.SharedKeys.v24983, maskMove53), (EN.Certificate.SharedKeys.v25053, maskMove19), (EN.Certificate.SharedKeys.v27370, maskMove42), (EN.Certificate.SharedKeys.v27392, maskMove20), (EN.Certificate.SharedKeys.v28838, maskMove54), (EN.Certificate.SharedKeys.v28916, maskMove23), (EN.Certificate.SharedKeys.v29566, maskMove44), (EN.Certificate.SharedKeys.v29657, maskMove24), (EN.Certificate.SharedKeys.v28030, maskMove55), (EN.Certificate.SharedKeys.v28073, maskMove27), (EN.Certificate.SharedKeys.v29568, maskMove46), (EN.Certificate.SharedKeys.v29659, maskMove28), (EN.Certificate.SharedKeys.v30144, maskMove56), (EN.Certificate.SharedKeys.v30235, maskMove31), (EN.Certificate.SharedKeys.v30264, maskMove48), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2019497) 67108864, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05812, maskMove0), (EN.Certificate.SharedKeys.v18199, maskMove57), (EN.Certificate.SharedKeys.v18372, maskMove5), (EN.Certificate.SharedKeys.v19192, maskMove35), (EN.Certificate.SharedKeys.v19331, maskMove6), (EN.Certificate.SharedKeys.v22316, maskMove50), (EN.Certificate.SharedKeys.v22476, maskMove7), (EN.Certificate.SharedKeys.v23066, maskMove36), (EN.Certificate.SharedKeys.v23162, maskMove8), (EN.Certificate.SharedKeys.v25717, maskMove58), (EN.Certificate.SharedKeys.v25735, maskMove13), (EN.Certificate.SharedKeys.v26372, maskMove39), (EN.Certificate.SharedKeys.v26424, maskMove14), (EN.Certificate.SharedKeys.v26381, maskMove52), (EN.Certificate.SharedKeys.v26427, maskMove15), (EN.Certificate.SharedKeys.v27237, maskMove40), (EN.Certificate.SharedKeys.v27288, maskMove16), (EN.Certificate.SharedKeys.v27680, maskMove59), (EN.Certificate.SharedKeys.v27722, maskMove21), (EN.Certificate.SharedKeys.v28021, maskMove43), (EN.Certificate.SharedKeys.v28070, maskMove22), (EN.Certificate.SharedKeys.v28838, maskMove54), (EN.Certificate.SharedKeys.v28916, maskMove23), (EN.Certificate.SharedKeys.v29566, maskMove44), (EN.Certificate.SharedKeys.v29657, maskMove24), (EN.Certificate.SharedKeys.v29856, maskMove60), (EN.Certificate.SharedKeys.v29902, maskMove29), (EN.Certificate.SharedKeys.v30142, maskMove47), (EN.Certificate.SharedKeys.v30233, maskMove30), (EN.Certificate.SharedKeys.v30144, maskMove56), (EN.Certificate.SharedKeys.v30235, maskMove31), (EN.Certificate.SharedKeys.v30264, maskMove48), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1202375) 67108864, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05811, maskMove0), (EN.Certificate.SharedKeys.v18190, maskMove61), (EN.Certificate.SharedKeys.v18368, maskMove9), (EN.Certificate.SharedKeys.v22320, maskMove37), (EN.Certificate.SharedKeys.v22479, maskMove10), (EN.Certificate.SharedKeys.v19195, maskMove51), (EN.Certificate.SharedKeys.v19333, maskMove11), (EN.Certificate.SharedKeys.v23073, maskMove38), (EN.Certificate.SharedKeys.v23167, maskMove12), (EN.Certificate.SharedKeys.v25717, maskMove58), (EN.Certificate.SharedKeys.v25735, maskMove13), (EN.Certificate.SharedKeys.v26372, maskMove39), (EN.Certificate.SharedKeys.v26424, maskMove14), (EN.Certificate.SharedKeys.v26381, maskMove52), (EN.Certificate.SharedKeys.v26427, maskMove15), (EN.Certificate.SharedKeys.v27237, maskMove40), (EN.Certificate.SharedKeys.v27288, maskMove16), (EN.Certificate.SharedKeys.v27689, maskMove62), (EN.Certificate.SharedKeys.v27725, maskMove25), (EN.Certificate.SharedKeys.v28840, maskMove45), (EN.Certificate.SharedKeys.v28918, maskMove26), (EN.Certificate.SharedKeys.v28030, maskMove55), (EN.Certificate.SharedKeys.v28073, maskMove27), (EN.Certificate.SharedKeys.v29568, maskMove46), (EN.Certificate.SharedKeys.v29659, maskMove28), (EN.Certificate.SharedKeys.v29856, maskMove60), (EN.Certificate.SharedKeys.v29902, maskMove29), (EN.Certificate.SharedKeys.v30142, maskMove47), (EN.Certificate.SharedKeys.v30233, maskMove30), (EN.Certificate.SharedKeys.v30144, maskMove56), (EN.Certificate.SharedKeys.v30235, maskMove31), (EN.Certificate.SharedKeys.v30264, maskMove48), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-103477) 67108864, #[(⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05810, maskMove0), (EN.Certificate.SharedKeys.v24539, maskMove63), (EN.Certificate.SharedKeys.v24623, maskMove17), (EN.Certificate.SharedKeys.v24980, maskMove41), (EN.Certificate.SharedKeys.v25051, maskMove18), (EN.Certificate.SharedKeys.v24983, maskMove53), (EN.Certificate.SharedKeys.v25053, maskMove19), (EN.Certificate.SharedKeys.v27370, maskMove42), (EN.Certificate.SharedKeys.v27392, maskMove20), (EN.Certificate.SharedKeys.v27680, maskMove59), (EN.Certificate.SharedKeys.v27722, maskMove21), (EN.Certificate.SharedKeys.v28021, maskMove43), (EN.Certificate.SharedKeys.v28070, maskMove22), (EN.Certificate.SharedKeys.v28838, maskMove54), (EN.Certificate.SharedKeys.v28916, maskMove23), (EN.Certificate.SharedKeys.v29566, maskMove44), (EN.Certificate.SharedKeys.v29657, maskMove24), (EN.Certificate.SharedKeys.v27689, maskMove62), (EN.Certificate.SharedKeys.v27725, maskMove25), (EN.Certificate.SharedKeys.v28840, maskMove45), (EN.Certificate.SharedKeys.v28918, maskMove26), (EN.Certificate.SharedKeys.v28030, maskMove55), (EN.Certificate.SharedKeys.v28073, maskMove27), (EN.Certificate.SharedKeys.v29568, maskMove46), (EN.Certificate.SharedKeys.v29659, maskMove28), (EN.Certificate.SharedKeys.v29856, maskMove60), (EN.Certificate.SharedKeys.v29902, maskMove29), (EN.Certificate.SharedKeys.v30142, maskMove47), (EN.Certificate.SharedKeys.v30233, maskMove30), (EN.Certificate.SharedKeys.v30144, maskMove56), (EN.Certificate.SharedKeys.v30235, maskMove31), (EN.Certificate.SharedKeys.v30264, maskMove48), (EN.Certificate.SharedKeys.v30300, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1555015) 33554432, #[(⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03088, maskMove64), (EN.Certificate.SharedKeys.v05820, maskMove0), (EN.Certificate.SharedKeys.v08060, maskMove65), (EN.Certificate.SharedKeys.v08060, maskMove66), (EN.Certificate.SharedKeys.v10928, maskMove67), (EN.Certificate.SharedKeys.v10203, maskMove68), (EN.Certificate.SharedKeys.v11467, maskMove69), (EN.Certificate.SharedKeys.v13356, maskMove70), (EN.Certificate.SharedKeys.v14300, maskMove71), (EN.Certificate.SharedKeys.v10203, maskMove72), (EN.Certificate.SharedKeys.v13356, maskMove73), (EN.Certificate.SharedKeys.v11467, maskMove74), (EN.Certificate.SharedKeys.v14300, maskMove75), (EN.Certificate.SharedKeys.v14648, maskMove76), (EN.Certificate.SharedKeys.v15120, maskMove77), (EN.Certificate.SharedKeys.v15120, maskMove78), (EN.Certificate.SharedKeys.v15421, maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1396369) 67108864, #[(⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03087, maskMove64), (EN.Certificate.SharedKeys.v06548, maskMove80), (EN.Certificate.SharedKeys.v08060, maskMove65), (EN.Certificate.SharedKeys.v10262, maskMove81), (EN.Certificate.SharedKeys.v10928, maskMove67), (EN.Certificate.SharedKeys.v10612, maskMove82), (EN.Certificate.SharedKeys.v11467, maskMove69), (EN.Certificate.SharedKeys.v13786, maskMove83), (EN.Certificate.SharedKeys.v14300, maskMove71), (EN.Certificate.SharedKeys.v12643, maskMove84), (EN.Certificate.SharedKeys.v13356, maskMove73), (EN.Certificate.SharedKeys.v13786, maskMove85), (EN.Certificate.SharedKeys.v14300, maskMove75), (EN.Certificate.SharedKeys.v14817, maskMove86), (EN.Certificate.SharedKeys.v15120, maskMove77), (EN.Certificate.SharedKeys.v15259, maskMove87), (EN.Certificate.SharedKeys.v15421, maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1396369) 67108864, #[(⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03087, maskMove64), (EN.Certificate.SharedKeys.v06548, maskMove80), (EN.Certificate.SharedKeys.v08060, maskMove65), (EN.Certificate.SharedKeys.v10262, maskMove81), (EN.Certificate.SharedKeys.v10928, maskMove67), (EN.Certificate.SharedKeys.v10612, maskMove82), (EN.Certificate.SharedKeys.v11467, maskMove69), (EN.Certificate.SharedKeys.v13786, maskMove83), (EN.Certificate.SharedKeys.v14300, maskMove71), (EN.Certificate.SharedKeys.v12643, maskMove84), (EN.Certificate.SharedKeys.v13356, maskMove73), (EN.Certificate.SharedKeys.v13786, maskMove85), (EN.Certificate.SharedKeys.v14300, maskMove75), (EN.Certificate.SharedKeys.v14817, maskMove86), (EN.Certificate.SharedKeys.v15120, maskMove77), (EN.Certificate.SharedKeys.v15259, maskMove87), (EN.Certificate.SharedKeys.v15421, maskMove79)]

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
  replayPatternAt 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-470527) 33554432, #[(⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03086, maskMove64), (EN.Certificate.SharedKeys.v08759, maskMove88), (EN.Certificate.SharedKeys.v10203, maskMove68), (EN.Certificate.SharedKeys.v10612, maskMove82), (EN.Certificate.SharedKeys.v11467, maskMove69), (EN.Certificate.SharedKeys.v12643, maskMove89), (EN.Certificate.SharedKeys.v13356, maskMove70), (EN.Certificate.SharedKeys.v13786, maskMove83), (EN.Certificate.SharedKeys.v14300, maskMove71), (EN.Certificate.SharedKeys.v13536, maskMove90), (EN.Certificate.SharedKeys.v14648, maskMove76), (EN.Certificate.SharedKeys.v14817, maskMove86), (EN.Certificate.SharedKeys.v15120, maskMove77), (EN.Certificate.SharedKeys.v14817, maskMove91), (EN.Certificate.SharedKeys.v15120, maskMove78), (EN.Certificate.SharedKeys.v15259, maskMove87), (EN.Certificate.SharedKeys.v15421, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-470527) 33554432, #[(⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03086, maskMove64), (EN.Certificate.SharedKeys.v08759, maskMove88), (EN.Certificate.SharedKeys.v10203, maskMove68), (EN.Certificate.SharedKeys.v10612, maskMove82), (EN.Certificate.SharedKeys.v11467, maskMove69), (EN.Certificate.SharedKeys.v12643, maskMove89), (EN.Certificate.SharedKeys.v13356, maskMove70), (EN.Certificate.SharedKeys.v13786, maskMove83), (EN.Certificate.SharedKeys.v14300, maskMove71), (EN.Certificate.SharedKeys.v13536, maskMove90), (EN.Certificate.SharedKeys.v14648, maskMove76), (EN.Certificate.SharedKeys.v14817, maskMove86), (EN.Certificate.SharedKeys.v15120, maskMove77), (EN.Certificate.SharedKeys.v14817, maskMove91), (EN.Certificate.SharedKeys.v15120, maskMove78), (EN.Certificate.SharedKeys.v15259, maskMove87), (EN.Certificate.SharedKeys.v15421, maskMove79)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (60245) 33554432, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05820, maskMove0), (EN.Certificate.SharedKeys.v16397, maskMove1), (EN.Certificate.SharedKeys.v17234, maskMove2), (EN.Certificate.SharedKeys.v17234, maskMove3), (EN.Certificate.SharedKeys.v18828, maskMove4), (EN.Certificate.SharedKeys.v18371, maskMove92), (EN.Certificate.SharedKeys.v19332, maskMove6), (EN.Certificate.SharedKeys.v22477, maskMove7), (EN.Certificate.SharedKeys.v23164, maskMove8), (EN.Certificate.SharedKeys.v18371, maskMove9), (EN.Certificate.SharedKeys.v22477, maskMove10), (EN.Certificate.SharedKeys.v19332, maskMove11), (EN.Certificate.SharedKeys.v23164, maskMove12), (EN.Certificate.SharedKeys.v25737, maskMove93), (EN.Certificate.SharedKeys.v26426, maskMove14), (EN.Certificate.SharedKeys.v26426, maskMove15), (EN.Certificate.SharedKeys.v27289, maskMove16), (EN.Certificate.SharedKeys.v24624, maskMove17), (EN.Certificate.SharedKeys.v25052, maskMove18), (EN.Certificate.SharedKeys.v25052, maskMove19), (EN.Certificate.SharedKeys.v27393, maskMove20), (EN.Certificate.SharedKeys.v27724, maskMove21), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v28917, maskMove23), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v27724, maskMove25), (EN.Certificate.SharedKeys.v28917, maskMove26), (EN.Certificate.SharedKeys.v28072, maskMove27), (EN.Certificate.SharedKeys.v29658, maskMove28), (EN.Certificate.SharedKeys.v29903, maskMove29), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30234, maskMove31), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (606145) 67108864, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05819, maskMove94), (EN.Certificate.SharedKeys.v17010, maskMove33), (EN.Certificate.SharedKeys.v17234, maskMove2), (EN.Certificate.SharedKeys.v18708, maskMove34), (EN.Certificate.SharedKeys.v18828, maskMove4), (EN.Certificate.SharedKeys.v19193, maskMove35), (EN.Certificate.SharedKeys.v19332, maskMove6), (EN.Certificate.SharedKeys.v23068, maskMove36), (EN.Certificate.SharedKeys.v23164, maskMove8), (EN.Certificate.SharedKeys.v22317, maskMove37), (EN.Certificate.SharedKeys.v22477, maskMove10), (EN.Certificate.SharedKeys.v23068, maskMove38), (EN.Certificate.SharedKeys.v23164, maskMove12), (EN.Certificate.SharedKeys.v26375, maskMove39), (EN.Certificate.SharedKeys.v26426, maskMove14), (EN.Certificate.SharedKeys.v27238, maskMove40), (EN.Certificate.SharedKeys.v27289, maskMove16), (EN.Certificate.SharedKeys.v24981, maskMove41), (EN.Certificate.SharedKeys.v25052, maskMove18), (EN.Certificate.SharedKeys.v27371, maskMove42), (EN.Certificate.SharedKeys.v27393, maskMove20), (EN.Certificate.SharedKeys.v28024, maskMove43), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v29567, maskMove44), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v28839, maskMove45), (EN.Certificate.SharedKeys.v28917, maskMove26), (EN.Certificate.SharedKeys.v29567, maskMove46), (EN.Certificate.SharedKeys.v29658, maskMove28), (EN.Certificate.SharedKeys.v30143, maskMove47), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30265, maskMove48), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (606145) 67108864, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05819, maskMove94), (EN.Certificate.SharedKeys.v17010, maskMove33), (EN.Certificate.SharedKeys.v17234, maskMove2), (EN.Certificate.SharedKeys.v18708, maskMove34), (EN.Certificate.SharedKeys.v18828, maskMove4), (EN.Certificate.SharedKeys.v19193, maskMove35), (EN.Certificate.SharedKeys.v19332, maskMove6), (EN.Certificate.SharedKeys.v23068, maskMove36), (EN.Certificate.SharedKeys.v23164, maskMove8), (EN.Certificate.SharedKeys.v22317, maskMove37), (EN.Certificate.SharedKeys.v22477, maskMove10), (EN.Certificate.SharedKeys.v23068, maskMove38), (EN.Certificate.SharedKeys.v23164, maskMove12), (EN.Certificate.SharedKeys.v26375, maskMove39), (EN.Certificate.SharedKeys.v26426, maskMove14), (EN.Certificate.SharedKeys.v27238, maskMove40), (EN.Certificate.SharedKeys.v27289, maskMove16), (EN.Certificate.SharedKeys.v24981, maskMove41), (EN.Certificate.SharedKeys.v25052, maskMove18), (EN.Certificate.SharedKeys.v27371, maskMove42), (EN.Certificate.SharedKeys.v27393, maskMove20), (EN.Certificate.SharedKeys.v28024, maskMove43), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v29567, maskMove44), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v28839, maskMove45), (EN.Certificate.SharedKeys.v28917, maskMove26), (EN.Certificate.SharedKeys.v29567, maskMove46), (EN.Certificate.SharedKeys.v29658, maskMove28), (EN.Certificate.SharedKeys.v30143, maskMove47), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30265, maskMove48), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (16943) 4194304, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05818, maskMove94), (EN.Certificate.SharedKeys.v18193, maskMove57), (EN.Certificate.SharedKeys.v18371, maskMove92), (EN.Certificate.SharedKeys.v19193, maskMove35), (EN.Certificate.SharedKeys.v19332, maskMove6), (EN.Certificate.SharedKeys.v22317, maskMove50), (EN.Certificate.SharedKeys.v22477, maskMove7), (EN.Certificate.SharedKeys.v23068, maskMove36), (EN.Certificate.SharedKeys.v23164, maskMove8), (EN.Certificate.SharedKeys.v25719, maskMove95), (EN.Certificate.SharedKeys.v25737, maskMove93), (EN.Certificate.SharedKeys.v26375, maskMove39), (EN.Certificate.SharedKeys.v26426, maskMove14), (EN.Certificate.SharedKeys.v26375, maskMove52), (EN.Certificate.SharedKeys.v26426, maskMove15), (EN.Certificate.SharedKeys.v27238, maskMove40), (EN.Certificate.SharedKeys.v27289, maskMove16), (EN.Certificate.SharedKeys.v27683, maskMove59), (EN.Certificate.SharedKeys.v27724, maskMove21), (EN.Certificate.SharedKeys.v28024, maskMove43), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v28839, maskMove54), (EN.Certificate.SharedKeys.v28917, maskMove23), (EN.Certificate.SharedKeys.v29567, maskMove44), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v29857, maskMove60), (EN.Certificate.SharedKeys.v29903, maskMove29), (EN.Certificate.SharedKeys.v30143, maskMove47), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30143, maskMove56), (EN.Certificate.SharedKeys.v30234, maskMove31), (EN.Certificate.SharedKeys.v30265, maskMove48), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (16943) 4194304, #[(⟨6, 703, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05818, maskMove94), (EN.Certificate.SharedKeys.v18193, maskMove57), (EN.Certificate.SharedKeys.v18371, maskMove92), (EN.Certificate.SharedKeys.v19193, maskMove35), (EN.Certificate.SharedKeys.v19332, maskMove6), (EN.Certificate.SharedKeys.v22317, maskMove50), (EN.Certificate.SharedKeys.v22477, maskMove7), (EN.Certificate.SharedKeys.v23068, maskMove36), (EN.Certificate.SharedKeys.v23164, maskMove8), (EN.Certificate.SharedKeys.v25719, maskMove95), (EN.Certificate.SharedKeys.v25737, maskMove93), (EN.Certificate.SharedKeys.v26375, maskMove39), (EN.Certificate.SharedKeys.v26426, maskMove14), (EN.Certificate.SharedKeys.v26375, maskMove52), (EN.Certificate.SharedKeys.v26426, maskMove15), (EN.Certificate.SharedKeys.v27238, maskMove40), (EN.Certificate.SharedKeys.v27289, maskMove16), (EN.Certificate.SharedKeys.v27683, maskMove59), (EN.Certificate.SharedKeys.v27724, maskMove21), (EN.Certificate.SharedKeys.v28024, maskMove43), (EN.Certificate.SharedKeys.v28072, maskMove22), (EN.Certificate.SharedKeys.v28839, maskMove54), (EN.Certificate.SharedKeys.v28917, maskMove23), (EN.Certificate.SharedKeys.v29567, maskMove44), (EN.Certificate.SharedKeys.v29658, maskMove24), (EN.Certificate.SharedKeys.v29857, maskMove60), (EN.Certificate.SharedKeys.v29903, maskMove29), (EN.Certificate.SharedKeys.v30143, maskMove47), (EN.Certificate.SharedKeys.v30234, maskMove30), (EN.Certificate.SharedKeys.v30143, maskMove56), (EN.Certificate.SharedKeys.v30234, maskMove31), (EN.Certificate.SharedKeys.v30265, maskMove48), (EN.Certificate.SharedKeys.v30301, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06256
end
