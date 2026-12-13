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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06144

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
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1591679
  destination := 44415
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
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1137661) 67108864, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05739, maskMove0), (EN.Certificate.SharedKeys.v16383, maskMove1), (EN.Certificate.SharedKeys.v17204, maskMove2), (EN.Certificate.SharedKeys.v17210, maskMove3), (EN.Certificate.SharedKeys.v18801, maskMove4), (EN.Certificate.SharedKeys.v18351, maskMove5), (EN.Certificate.SharedKeys.v19300, maskMove6), (EN.Certificate.SharedKeys.v22442, maskMove7), (EN.Certificate.SharedKeys.v23126, maskMove8), (EN.Certificate.SharedKeys.v18357, maskMove9), (EN.Certificate.SharedKeys.v22449, maskMove10), (EN.Certificate.SharedKeys.v19314, maskMove11), (EN.Certificate.SharedKeys.v23134, maskMove12), (EN.Certificate.SharedKeys.v25732, maskMove13), (EN.Certificate.SharedKeys.v26393, maskMove14), (EN.Certificate.SharedKeys.v26402, maskMove15), (EN.Certificate.SharedKeys.v27258, maskMove16), (EN.Certificate.SharedKeys.v24606, maskMove17), (EN.Certificate.SharedKeys.v25023, maskMove18), (EN.Certificate.SharedKeys.v25031, maskMove19), (EN.Certificate.SharedKeys.v27381, maskMove20), (EN.Certificate.SharedKeys.v27700, maskMove21), (EN.Certificate.SharedKeys.v28042, maskMove22), (EN.Certificate.SharedKeys.v28863, maskMove23), (EN.Certificate.SharedKeys.v29593, maskMove24), (EN.Certificate.SharedKeys.v27708, maskMove25), (EN.Certificate.SharedKeys.v28872, maskMove26), (EN.Certificate.SharedKeys.v28051, maskMove27), (EN.Certificate.SharedKeys.v29603, maskMove28), (EN.Certificate.SharedKeys.v29876, maskMove29), (EN.Certificate.SharedKeys.v30169, maskMove30), (EN.Certificate.SharedKeys.v30179, maskMove31), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5843) 16777216, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05738, maskMove0), (EN.Certificate.SharedKeys.v16977, maskMove33), (EN.Certificate.SharedKeys.v17204, maskMove2), (EN.Certificate.SharedKeys.v18687, maskMove34), (EN.Certificate.SharedKeys.v18801, maskMove4), (EN.Certificate.SharedKeys.v19151, maskMove35), (EN.Certificate.SharedKeys.v19300, maskMove6), (EN.Certificate.SharedKeys.v23019, maskMove36), (EN.Certificate.SharedKeys.v23126, maskMove8), (EN.Certificate.SharedKeys.v22286, maskMove37), (EN.Certificate.SharedKeys.v22449, maskMove10), (EN.Certificate.SharedKeys.v23027, maskMove38), (EN.Certificate.SharedKeys.v23134, maskMove12), (EN.Certificate.SharedKeys.v26326, maskMove39), (EN.Certificate.SharedKeys.v26393, maskMove14), (EN.Certificate.SharedKeys.v27207, maskMove40), (EN.Certificate.SharedKeys.v27258, maskMove16), (EN.Certificate.SharedKeys.v24939, maskMove41), (EN.Certificate.SharedKeys.v25023, maskMove18), (EN.Certificate.SharedKeys.v27345, maskMove42), (EN.Certificate.SharedKeys.v27381, maskMove20), (EN.Certificate.SharedKeys.v27975, maskMove43), (EN.Certificate.SharedKeys.v28042, maskMove22), (EN.Certificate.SharedKeys.v29502, maskMove44), (EN.Certificate.SharedKeys.v29593, maskMove24), (EN.Certificate.SharedKeys.v28794, maskMove45), (EN.Certificate.SharedKeys.v28872, maskMove26), (EN.Certificate.SharedKeys.v29512, maskMove46), (EN.Certificate.SharedKeys.v29603, maskMove28), (EN.Certificate.SharedKeys.v30078, maskMove47), (EN.Certificate.SharedKeys.v30169, maskMove30), (EN.Certificate.SharedKeys.v30248, maskMove48), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (405225) 67108864, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05737, maskMove0), (EN.Certificate.SharedKeys.v16983, maskMove49), (EN.Certificate.SharedKeys.v17210, maskMove3), (EN.Certificate.SharedKeys.v18687, maskMove34), (EN.Certificate.SharedKeys.v18801, maskMove4), (EN.Certificate.SharedKeys.v22278, maskMove50), (EN.Certificate.SharedKeys.v22442, maskMove7), (EN.Certificate.SharedKeys.v23019, maskMove36), (EN.Certificate.SharedKeys.v23126, maskMove8), (EN.Certificate.SharedKeys.v19167, maskMove51), (EN.Certificate.SharedKeys.v19314, maskMove11), (EN.Certificate.SharedKeys.v23027, maskMove38), (EN.Certificate.SharedKeys.v23134, maskMove12), (EN.Certificate.SharedKeys.v26342, maskMove52), (EN.Certificate.SharedKeys.v26402, maskMove15), (EN.Certificate.SharedKeys.v27207, maskMove40), (EN.Certificate.SharedKeys.v27258, maskMove16), (EN.Certificate.SharedKeys.v24947, maskMove53), (EN.Certificate.SharedKeys.v25031, maskMove19), (EN.Certificate.SharedKeys.v27345, maskMove42), (EN.Certificate.SharedKeys.v27381, maskMove20), (EN.Certificate.SharedKeys.v28785, maskMove54), (EN.Certificate.SharedKeys.v28863, maskMove23), (EN.Certificate.SharedKeys.v29502, maskMove44), (EN.Certificate.SharedKeys.v29593, maskMove24), (EN.Certificate.SharedKeys.v27991, maskMove55), (EN.Certificate.SharedKeys.v28051, maskMove27), (EN.Certificate.SharedKeys.v29512, maskMove46), (EN.Certificate.SharedKeys.v29603, maskMove28), (EN.Certificate.SharedKeys.v30088, maskMove56), (EN.Certificate.SharedKeys.v30179, maskMove31), (EN.Certificate.SharedKeys.v30248, maskMove48), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (52957) 16777216, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05736, maskMove0), (EN.Certificate.SharedKeys.v18168, maskMove57), (EN.Certificate.SharedKeys.v18351, maskMove5), (EN.Certificate.SharedKeys.v19151, maskMove35), (EN.Certificate.SharedKeys.v19300, maskMove6), (EN.Certificate.SharedKeys.v22278, maskMove50), (EN.Certificate.SharedKeys.v22442, maskMove7), (EN.Certificate.SharedKeys.v23019, maskMove36), (EN.Certificate.SharedKeys.v23126, maskMove8), (EN.Certificate.SharedKeys.v25708, maskMove58), (EN.Certificate.SharedKeys.v25732, maskMove13), (EN.Certificate.SharedKeys.v26326, maskMove39), (EN.Certificate.SharedKeys.v26393, maskMove14), (EN.Certificate.SharedKeys.v26342, maskMove52), (EN.Certificate.SharedKeys.v26402, maskMove15), (EN.Certificate.SharedKeys.v27207, maskMove40), (EN.Certificate.SharedKeys.v27258, maskMove16), (EN.Certificate.SharedKeys.v27644, maskMove59), (EN.Certificate.SharedKeys.v27700, maskMove21), (EN.Certificate.SharedKeys.v27975, maskMove43), (EN.Certificate.SharedKeys.v28042, maskMove22), (EN.Certificate.SharedKeys.v28785, maskMove54), (EN.Certificate.SharedKeys.v28863, maskMove23), (EN.Certificate.SharedKeys.v29502, maskMove44), (EN.Certificate.SharedKeys.v29593, maskMove24), (EN.Certificate.SharedKeys.v29830, maskMove60), (EN.Certificate.SharedKeys.v29876, maskMove29), (EN.Certificate.SharedKeys.v30078, maskMove47), (EN.Certificate.SharedKeys.v30169, maskMove30), (EN.Certificate.SharedKeys.v30088, maskMove56), (EN.Certificate.SharedKeys.v30179, maskMove31), (EN.Certificate.SharedKeys.v30248, maskMove48), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (46531) 16777216, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05735, maskMove0), (EN.Certificate.SharedKeys.v18178, maskMove61), (EN.Certificate.SharedKeys.v18357, maskMove9), (EN.Certificate.SharedKeys.v22286, maskMove37), (EN.Certificate.SharedKeys.v22449, maskMove10), (EN.Certificate.SharedKeys.v19167, maskMove51), (EN.Certificate.SharedKeys.v19314, maskMove11), (EN.Certificate.SharedKeys.v23027, maskMove38), (EN.Certificate.SharedKeys.v23134, maskMove12), (EN.Certificate.SharedKeys.v25708, maskMove58), (EN.Certificate.SharedKeys.v25732, maskMove13), (EN.Certificate.SharedKeys.v26326, maskMove39), (EN.Certificate.SharedKeys.v26393, maskMove14), (EN.Certificate.SharedKeys.v26342, maskMove52), (EN.Certificate.SharedKeys.v26402, maskMove15), (EN.Certificate.SharedKeys.v27207, maskMove40), (EN.Certificate.SharedKeys.v27258, maskMove16), (EN.Certificate.SharedKeys.v27658, maskMove62), (EN.Certificate.SharedKeys.v27708, maskMove25), (EN.Certificate.SharedKeys.v28794, maskMove45), (EN.Certificate.SharedKeys.v28872, maskMove26), (EN.Certificate.SharedKeys.v27991, maskMove55), (EN.Certificate.SharedKeys.v28051, maskMove27), (EN.Certificate.SharedKeys.v29512, maskMove46), (EN.Certificate.SharedKeys.v29603, maskMove28), (EN.Certificate.SharedKeys.v29830, maskMove60), (EN.Certificate.SharedKeys.v29876, maskMove29), (EN.Certificate.SharedKeys.v30078, maskMove47), (EN.Certificate.SharedKeys.v30169, maskMove30), (EN.Certificate.SharedKeys.v30088, maskMove56), (EN.Certificate.SharedKeys.v30179, maskMove31), (EN.Certificate.SharedKeys.v30248, maskMove48), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-532859) 67108864, #[(⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05734, maskMove0), (EN.Certificate.SharedKeys.v24523, maskMove63), (EN.Certificate.SharedKeys.v24606, maskMove17), (EN.Certificate.SharedKeys.v24939, maskMove41), (EN.Certificate.SharedKeys.v25023, maskMove18), (EN.Certificate.SharedKeys.v24947, maskMove53), (EN.Certificate.SharedKeys.v25031, maskMove19), (EN.Certificate.SharedKeys.v27345, maskMove42), (EN.Certificate.SharedKeys.v27381, maskMove20), (EN.Certificate.SharedKeys.v27644, maskMove59), (EN.Certificate.SharedKeys.v27700, maskMove21), (EN.Certificate.SharedKeys.v27975, maskMove43), (EN.Certificate.SharedKeys.v28042, maskMove22), (EN.Certificate.SharedKeys.v28785, maskMove54), (EN.Certificate.SharedKeys.v28863, maskMove23), (EN.Certificate.SharedKeys.v29502, maskMove44), (EN.Certificate.SharedKeys.v29593, maskMove24), (EN.Certificate.SharedKeys.v27658, maskMove62), (EN.Certificate.SharedKeys.v27708, maskMove25), (EN.Certificate.SharedKeys.v28794, maskMove45), (EN.Certificate.SharedKeys.v28872, maskMove26), (EN.Certificate.SharedKeys.v27991, maskMove55), (EN.Certificate.SharedKeys.v28051, maskMove27), (EN.Certificate.SharedKeys.v29512, maskMove46), (EN.Certificate.SharedKeys.v29603, maskMove28), (EN.Certificate.SharedKeys.v29830, maskMove60), (EN.Certificate.SharedKeys.v29876, maskMove29), (EN.Certificate.SharedKeys.v30078, maskMove47), (EN.Certificate.SharedKeys.v30169, maskMove30), (EN.Certificate.SharedKeys.v30088, maskMove56), (EN.Certificate.SharedKeys.v30179, maskMove31), (EN.Certificate.SharedKeys.v30248, maskMove48), (EN.Certificate.SharedKeys.v30284, maskMove32)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1033407) 67108864, #[(⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02944, maskMove64), (EN.Certificate.SharedKeys.v05746, maskMove0), (EN.Certificate.SharedKeys.v07954, maskMove65), (EN.Certificate.SharedKeys.v07987, maskMove66), (EN.Certificate.SharedKeys.v10831, maskMove67), (EN.Certificate.SharedKeys.v10057, maskMove68), (EN.Certificate.SharedKeys.v11306, maskMove69), (EN.Certificate.SharedKeys.v13239, maskMove70), (EN.Certificate.SharedKeys.v14176, maskMove71), (EN.Certificate.SharedKeys.v10144, maskMove72), (EN.Certificate.SharedKeys.v13293, maskMove73), (EN.Certificate.SharedKeys.v11400, maskMove74), (EN.Certificate.SharedKeys.v14214, maskMove75), (EN.Certificate.SharedKeys.v14604, maskMove76), (EN.Certificate.SharedKeys.v14961, maskMove77), (EN.Certificate.SharedKeys.v15020, maskMove78), (EN.Certificate.SharedKeys.v15365, maskMove79)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1620019) 67108864, #[(⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02943, maskMove64), (EN.Certificate.SharedKeys.v06618, maskMove80), (EN.Certificate.SharedKeys.v07954, maskMove65), (EN.Certificate.SharedKeys.v10253, maskMove81), (EN.Certificate.SharedKeys.v10831, maskMove67), (EN.Certificate.SharedKeys.v10626, maskMove82), (EN.Certificate.SharedKeys.v11306, maskMove69), (EN.Certificate.SharedKeys.v13728, maskMove83), (EN.Certificate.SharedKeys.v14176, maskMove71), (EN.Certificate.SharedKeys.v12716, maskMove84), (EN.Certificate.SharedKeys.v13293, maskMove73), (EN.Certificate.SharedKeys.v13775, maskMove85), (EN.Certificate.SharedKeys.v14214, maskMove75), (EN.Certificate.SharedKeys.v14726, maskMove86), (EN.Certificate.SharedKeys.v14961, maskMove77), (EN.Certificate.SharedKeys.v15203, maskMove87), (EN.Certificate.SharedKeys.v15365, maskMove79)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-709687) 67108864, #[(⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02942, maskMove64), (EN.Certificate.SharedKeys.v06639, maskMove88), (EN.Certificate.SharedKeys.v07987, maskMove66), (EN.Certificate.SharedKeys.v10253, maskMove81), (EN.Certificate.SharedKeys.v10831, maskMove67), (EN.Certificate.SharedKeys.v12677, maskMove89), (EN.Certificate.SharedKeys.v13239, maskMove70), (EN.Certificate.SharedKeys.v13728, maskMove83), (EN.Certificate.SharedKeys.v14176, maskMove71), (EN.Certificate.SharedKeys.v10689, maskMove90), (EN.Certificate.SharedKeys.v11400, maskMove74), (EN.Certificate.SharedKeys.v13775, maskMove85), (EN.Certificate.SharedKeys.v14214, maskMove75), (EN.Certificate.SharedKeys.v14832, maskMove91), (EN.Certificate.SharedKeys.v15020, maskMove78), (EN.Certificate.SharedKeys.v15203, maskMove87), (EN.Certificate.SharedKeys.v15365, maskMove79)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1330113) 67108864, #[(⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02941, maskMove64), (EN.Certificate.SharedKeys.v08661, maskMove92), (EN.Certificate.SharedKeys.v10057, maskMove68), (EN.Certificate.SharedKeys.v10626, maskMove82), (EN.Certificate.SharedKeys.v11306, maskMove69), (EN.Certificate.SharedKeys.v12677, maskMove89), (EN.Certificate.SharedKeys.v13239, maskMove70), (EN.Certificate.SharedKeys.v13728, maskMove83), (EN.Certificate.SharedKeys.v14176, maskMove71), (EN.Certificate.SharedKeys.v13462, maskMove93), (EN.Certificate.SharedKeys.v14604, maskMove76), (EN.Certificate.SharedKeys.v14726, maskMove86), (EN.Certificate.SharedKeys.v14961, maskMove77), (EN.Certificate.SharedKeys.v14832, maskMove91), (EN.Certificate.SharedKeys.v15020, maskMove78), (EN.Certificate.SharedKeys.v15203, maskMove87), (EN.Certificate.SharedKeys.v15365, maskMove79)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-422243) 33554432, #[(⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02940, maskMove64), (EN.Certificate.SharedKeys.v08871, maskMove94), (EN.Certificate.SharedKeys.v10144, maskMove72), (EN.Certificate.SharedKeys.v12716, maskMove84), (EN.Certificate.SharedKeys.v13293, maskMove73), (EN.Certificate.SharedKeys.v10689, maskMove90), (EN.Certificate.SharedKeys.v11400, maskMove74), (EN.Certificate.SharedKeys.v13775, maskMove85), (EN.Certificate.SharedKeys.v14214, maskMove75), (EN.Certificate.SharedKeys.v13462, maskMove93), (EN.Certificate.SharedKeys.v14604, maskMove76), (EN.Certificate.SharedKeys.v14726, maskMove86), (EN.Certificate.SharedKeys.v14961, maskMove77), (EN.Certificate.SharedKeys.v14832, maskMove91), (EN.Certificate.SharedKeys.v15020, maskMove78), (EN.Certificate.SharedKeys.v15203, maskMove87), (EN.Certificate.SharedKeys.v15365, maskMove79)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (517595) 16777216, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05746, maskMove0), (EN.Certificate.SharedKeys.v16384, maskMove1), (EN.Certificate.SharedKeys.v17212, maskMove2), (EN.Certificate.SharedKeys.v17218, maskMove3), (EN.Certificate.SharedKeys.v18808, maskMove4), (EN.Certificate.SharedKeys.v18343, maskMove95), (EN.Certificate.SharedKeys.v19301, maskMove6), (EN.Certificate.SharedKeys.v22452, maskMove7), (EN.Certificate.SharedKeys.v23138, maskMove8), (EN.Certificate.SharedKeys.v18358, maskMove96), (EN.Certificate.SharedKeys.v22461, maskMove10), (EN.Certificate.SharedKeys.v19317, maskMove11), (EN.Certificate.SharedKeys.v23145, maskMove12), (EN.Certificate.SharedKeys.v25726, maskMove97), (EN.Certificate.SharedKeys.v26394, maskMove14), (EN.Certificate.SharedKeys.v26404, maskMove98), (EN.Certificate.SharedKeys.v27259, maskMove16), (EN.Certificate.SharedKeys.v24614, maskMove17), (EN.Certificate.SharedKeys.v25034, maskMove99), (EN.Certificate.SharedKeys.v25042, maskMove19), (EN.Certificate.SharedKeys.v27382, maskMove100), (EN.Certificate.SharedKeys.v27701, maskMove21), (EN.Certificate.SharedKeys.v28043, maskMove22), (EN.Certificate.SharedKeys.v28874, maskMove23), (EN.Certificate.SharedKeys.v29605, maskMove24), (EN.Certificate.SharedKeys.v27710, maskMove25), (EN.Certificate.SharedKeys.v28883, maskMove26), (EN.Certificate.SharedKeys.v28053, maskMove27), (EN.Certificate.SharedKeys.v29615, maskMove28), (EN.Certificate.SharedKeys.v29877, maskMove29), (EN.Certificate.SharedKeys.v30181, maskMove30), (EN.Certificate.SharedKeys.v30191, maskMove31), (EN.Certificate.SharedKeys.v30285, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-138783) 33554432, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05745, maskMove0), (EN.Certificate.SharedKeys.v16986, maskMove33), (EN.Certificate.SharedKeys.v17212, maskMove2), (EN.Certificate.SharedKeys.v18688, maskMove34), (EN.Certificate.SharedKeys.v18808, maskMove4), (EN.Certificate.SharedKeys.v19153, maskMove35), (EN.Certificate.SharedKeys.v19301, maskMove6), (EN.Certificate.SharedKeys.v23031, maskMove36), (EN.Certificate.SharedKeys.v23138, maskMove8), (EN.Certificate.SharedKeys.v22298, maskMove37), (EN.Certificate.SharedKeys.v22461, maskMove10), (EN.Certificate.SharedKeys.v23040, maskMove38), (EN.Certificate.SharedKeys.v23145, maskMove12), (EN.Certificate.SharedKeys.v26327, maskMove39), (EN.Certificate.SharedKeys.v26394, maskMove14), (EN.Certificate.SharedKeys.v27208, maskMove40), (EN.Certificate.SharedKeys.v27259, maskMove16), (EN.Certificate.SharedKeys.v24958, maskMove41), (EN.Certificate.SharedKeys.v25034, maskMove99), (EN.Certificate.SharedKeys.v27353, maskMove42), (EN.Certificate.SharedKeys.v27382, maskMove100), (EN.Certificate.SharedKeys.v27976, maskMove43), (EN.Certificate.SharedKeys.v28043, maskMove22), (EN.Certificate.SharedKeys.v29514, maskMove44), (EN.Certificate.SharedKeys.v29605, maskMove24), (EN.Certificate.SharedKeys.v28805, maskMove45), (EN.Certificate.SharedKeys.v28883, maskMove26), (EN.Certificate.SharedKeys.v29524, maskMove46), (EN.Certificate.SharedKeys.v29615, maskMove28), (EN.Certificate.SharedKeys.v30090, maskMove47), (EN.Certificate.SharedKeys.v30181, maskMove30), (EN.Certificate.SharedKeys.v30249, maskMove48), (EN.Certificate.SharedKeys.v30285, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1232587) 67108864, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05744, maskMove0), (EN.Certificate.SharedKeys.v16993, maskMove49), (EN.Certificate.SharedKeys.v17218, maskMove3), (EN.Certificate.SharedKeys.v18688, maskMove34), (EN.Certificate.SharedKeys.v18808, maskMove4), (EN.Certificate.SharedKeys.v22290, maskMove50), (EN.Certificate.SharedKeys.v22452, maskMove7), (EN.Certificate.SharedKeys.v23031, maskMove36), (EN.Certificate.SharedKeys.v23138, maskMove8), (EN.Certificate.SharedKeys.v19170, maskMove51), (EN.Certificate.SharedKeys.v19317, maskMove11), (EN.Certificate.SharedKeys.v23040, maskMove38), (EN.Certificate.SharedKeys.v23145, maskMove12), (EN.Certificate.SharedKeys.v26346, maskMove52), (EN.Certificate.SharedKeys.v26404, maskMove98), (EN.Certificate.SharedKeys.v27208, maskMove40), (EN.Certificate.SharedKeys.v27259, maskMove16), (EN.Certificate.SharedKeys.v24965, maskMove53), (EN.Certificate.SharedKeys.v25042, maskMove19), (EN.Certificate.SharedKeys.v27353, maskMove42), (EN.Certificate.SharedKeys.v27382, maskMove100), (EN.Certificate.SharedKeys.v28796, maskMove54), (EN.Certificate.SharedKeys.v28874, maskMove23), (EN.Certificate.SharedKeys.v29514, maskMove44), (EN.Certificate.SharedKeys.v29605, maskMove24), (EN.Certificate.SharedKeys.v28003, maskMove55), (EN.Certificate.SharedKeys.v28053, maskMove27), (EN.Certificate.SharedKeys.v29524, maskMove46), (EN.Certificate.SharedKeys.v29615, maskMove28), (EN.Certificate.SharedKeys.v30100, maskMove56), (EN.Certificate.SharedKeys.v30191, maskMove31), (EN.Certificate.SharedKeys.v30249, maskMove48), (EN.Certificate.SharedKeys.v30285, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-211863) 67108864, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05743, maskMove0), (EN.Certificate.SharedKeys.v18155, maskMove57), (EN.Certificate.SharedKeys.v18343, maskMove95), (EN.Certificate.SharedKeys.v19153, maskMove35), (EN.Certificate.SharedKeys.v19301, maskMove6), (EN.Certificate.SharedKeys.v22290, maskMove50), (EN.Certificate.SharedKeys.v22452, maskMove7), (EN.Certificate.SharedKeys.v23031, maskMove36), (EN.Certificate.SharedKeys.v23138, maskMove8), (EN.Certificate.SharedKeys.v25695, maskMove58), (EN.Certificate.SharedKeys.v25726, maskMove97), (EN.Certificate.SharedKeys.v26327, maskMove39), (EN.Certificate.SharedKeys.v26394, maskMove14), (EN.Certificate.SharedKeys.v26346, maskMove52), (EN.Certificate.SharedKeys.v26404, maskMove98), (EN.Certificate.SharedKeys.v27208, maskMove40), (EN.Certificate.SharedKeys.v27259, maskMove16), (EN.Certificate.SharedKeys.v27645, maskMove59), (EN.Certificate.SharedKeys.v27701, maskMove21), (EN.Certificate.SharedKeys.v27976, maskMove43), (EN.Certificate.SharedKeys.v28043, maskMove22), (EN.Certificate.SharedKeys.v28796, maskMove54), (EN.Certificate.SharedKeys.v28874, maskMove23), (EN.Certificate.SharedKeys.v29514, maskMove44), (EN.Certificate.SharedKeys.v29605, maskMove24), (EN.Certificate.SharedKeys.v29831, maskMove60), (EN.Certificate.SharedKeys.v29877, maskMove29), (EN.Certificate.SharedKeys.v30090, maskMove47), (EN.Certificate.SharedKeys.v30181, maskMove30), (EN.Certificate.SharedKeys.v30100, maskMove56), (EN.Certificate.SharedKeys.v30191, maskMove31), (EN.Certificate.SharedKeys.v30249, maskMove48), (EN.Certificate.SharedKeys.v30285, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-313701) 33554432, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05742, maskMove0), (EN.Certificate.SharedKeys.v18179, maskMove61), (EN.Certificate.SharedKeys.v18358, maskMove96), (EN.Certificate.SharedKeys.v22298, maskMove37), (EN.Certificate.SharedKeys.v22461, maskMove10), (EN.Certificate.SharedKeys.v19170, maskMove51), (EN.Certificate.SharedKeys.v19317, maskMove11), (EN.Certificate.SharedKeys.v23040, maskMove38), (EN.Certificate.SharedKeys.v23145, maskMove12), (EN.Certificate.SharedKeys.v25695, maskMove58), (EN.Certificate.SharedKeys.v25726, maskMove97), (EN.Certificate.SharedKeys.v26327, maskMove39), (EN.Certificate.SharedKeys.v26394, maskMove14), (EN.Certificate.SharedKeys.v26346, maskMove52), (EN.Certificate.SharedKeys.v26404, maskMove98), (EN.Certificate.SharedKeys.v27208, maskMove40), (EN.Certificate.SharedKeys.v27259, maskMove16), (EN.Certificate.SharedKeys.v27669, maskMove62), (EN.Certificate.SharedKeys.v27710, maskMove25), (EN.Certificate.SharedKeys.v28805, maskMove45), (EN.Certificate.SharedKeys.v28883, maskMove26), (EN.Certificate.SharedKeys.v28003, maskMove55), (EN.Certificate.SharedKeys.v28053, maskMove27), (EN.Certificate.SharedKeys.v29524, maskMove46), (EN.Certificate.SharedKeys.v29615, maskMove28), (EN.Certificate.SharedKeys.v29831, maskMove60), (EN.Certificate.SharedKeys.v29877, maskMove29), (EN.Certificate.SharedKeys.v30090, maskMove47), (EN.Certificate.SharedKeys.v30181, maskMove30), (EN.Certificate.SharedKeys.v30100, maskMove56), (EN.Certificate.SharedKeys.v30191, maskMove31), (EN.Certificate.SharedKeys.v30249, maskMove48), (EN.Certificate.SharedKeys.v30285, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06160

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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1430753) 67108864, #[(⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05741, maskMove0), (EN.Certificate.SharedKeys.v24530, maskMove1), (EN.Certificate.SharedKeys.v24614, maskMove2), (EN.Certificate.SharedKeys.v24958, maskMove3), (EN.Certificate.SharedKeys.v25034, maskMove4), (EN.Certificate.SharedKeys.v24965, maskMove5), (EN.Certificate.SharedKeys.v25042, maskMove6), (EN.Certificate.SharedKeys.v27353, maskMove7), (EN.Certificate.SharedKeys.v27382, maskMove8), (EN.Certificate.SharedKeys.v27645, maskMove9), (EN.Certificate.SharedKeys.v27701, maskMove10), (EN.Certificate.SharedKeys.v27976, maskMove11), (EN.Certificate.SharedKeys.v28043, maskMove12), (EN.Certificate.SharedKeys.v28796, maskMove13), (EN.Certificate.SharedKeys.v28874, maskMove14), (EN.Certificate.SharedKeys.v29514, maskMove15), (EN.Certificate.SharedKeys.v29605, maskMove16), (EN.Certificate.SharedKeys.v27669, maskMove17), (EN.Certificate.SharedKeys.v27710, maskMove18), (EN.Certificate.SharedKeys.v28805, maskMove19), (EN.Certificate.SharedKeys.v28883, maskMove20), (EN.Certificate.SharedKeys.v28003, maskMove21), (EN.Certificate.SharedKeys.v28053, maskMove22), (EN.Certificate.SharedKeys.v29524, maskMove23), (EN.Certificate.SharedKeys.v29615, maskMove24), (EN.Certificate.SharedKeys.v29831, maskMove25), (EN.Certificate.SharedKeys.v29877, maskMove26), (EN.Certificate.SharedKeys.v30090, maskMove27), (EN.Certificate.SharedKeys.v30181, maskMove28), (EN.Certificate.SharedKeys.v30100, maskMove29), (EN.Certificate.SharedKeys.v30191, maskMove30), (EN.Certificate.SharedKeys.v30249, maskMove31), (EN.Certificate.SharedKeys.v30285, maskMove32)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1934423) 67108864, #[(⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02957, maskMove33), (EN.Certificate.SharedKeys.v05751, maskMove0), (EN.Certificate.SharedKeys.v07961, maskMove34), (EN.Certificate.SharedKeys.v07961, maskMove35), (EN.Certificate.SharedKeys.v10836, maskMove36), (EN.Certificate.SharedKeys.v10076, maskMove37), (EN.Certificate.SharedKeys.v11319, maskMove38), (EN.Certificate.SharedKeys.v13252, maskMove39), (EN.Certificate.SharedKeys.v14182, maskMove40), (EN.Certificate.SharedKeys.v10076, maskMove41), (EN.Certificate.SharedKeys.v13252, maskMove42), (EN.Certificate.SharedKeys.v11319, maskMove43), (EN.Certificate.SharedKeys.v14182, maskMove44), (EN.Certificate.SharedKeys.v14609, maskMove45), (EN.Certificate.SharedKeys.v14973, maskMove46), (EN.Certificate.SharedKeys.v14973, maskMove47), (EN.Certificate.SharedKeys.v15370, maskMove48)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-50289) 16777216, #[(⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02956, maskMove33), (EN.Certificate.SharedKeys.v06625, maskMove49), (EN.Certificate.SharedKeys.v07961, maskMove34), (EN.Certificate.SharedKeys.v10258, maskMove50), (EN.Certificate.SharedKeys.v10836, maskMove36), (EN.Certificate.SharedKeys.v10640, maskMove51), (EN.Certificate.SharedKeys.v11319, maskMove38), (EN.Certificate.SharedKeys.v13735, maskMove52), (EN.Certificate.SharedKeys.v14182, maskMove40), (EN.Certificate.SharedKeys.v12684, maskMove53), (EN.Certificate.SharedKeys.v13252, maskMove42), (EN.Certificate.SharedKeys.v13735, maskMove54), (EN.Certificate.SharedKeys.v14182, maskMove44), (EN.Certificate.SharedKeys.v14740, maskMove55), (EN.Certificate.SharedKeys.v14973, maskMove46), (EN.Certificate.SharedKeys.v15208, maskMove56), (EN.Certificate.SharedKeys.v15370, maskMove48)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-50289) 16777216, #[(⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02956, maskMove33), (EN.Certificate.SharedKeys.v06625, maskMove49), (EN.Certificate.SharedKeys.v07961, maskMove34), (EN.Certificate.SharedKeys.v10258, maskMove50), (EN.Certificate.SharedKeys.v10836, maskMove36), (EN.Certificate.SharedKeys.v10640, maskMove51), (EN.Certificate.SharedKeys.v11319, maskMove38), (EN.Certificate.SharedKeys.v13735, maskMove52), (EN.Certificate.SharedKeys.v14182, maskMove40), (EN.Certificate.SharedKeys.v12684, maskMove53), (EN.Certificate.SharedKeys.v13252, maskMove42), (EN.Certificate.SharedKeys.v13735, maskMove54), (EN.Certificate.SharedKeys.v14182, maskMove44), (EN.Certificate.SharedKeys.v14740, maskMove55), (EN.Certificate.SharedKeys.v14973, maskMove46), (EN.Certificate.SharedKeys.v15208, maskMove56), (EN.Certificate.SharedKeys.v15370, maskMove48)]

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
  replayPatternAt 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (186695) 33554432, #[(⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02955, maskMove33), (EN.Certificate.SharedKeys.v08696, maskMove57), (EN.Certificate.SharedKeys.v10076, maskMove37), (EN.Certificate.SharedKeys.v10640, maskMove51), (EN.Certificate.SharedKeys.v11319, maskMove38), (EN.Certificate.SharedKeys.v12684, maskMove58), (EN.Certificate.SharedKeys.v13252, maskMove39), (EN.Certificate.SharedKeys.v13735, maskMove52), (EN.Certificate.SharedKeys.v14182, maskMove40), (EN.Certificate.SharedKeys.v13482, maskMove59), (EN.Certificate.SharedKeys.v14609, maskMove45), (EN.Certificate.SharedKeys.v14740, maskMove55), (EN.Certificate.SharedKeys.v14973, maskMove46), (EN.Certificate.SharedKeys.v14740, maskMove60), (EN.Certificate.SharedKeys.v14973, maskMove47), (EN.Certificate.SharedKeys.v15208, maskMove56), (EN.Certificate.SharedKeys.v15370, maskMove48)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (186695) 33554432, #[(⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02955, maskMove33), (EN.Certificate.SharedKeys.v08696, maskMove57), (EN.Certificate.SharedKeys.v10076, maskMove37), (EN.Certificate.SharedKeys.v10640, maskMove51), (EN.Certificate.SharedKeys.v11319, maskMove38), (EN.Certificate.SharedKeys.v12684, maskMove58), (EN.Certificate.SharedKeys.v13252, maskMove39), (EN.Certificate.SharedKeys.v13735, maskMove52), (EN.Certificate.SharedKeys.v14182, maskMove40), (EN.Certificate.SharedKeys.v13482, maskMove59), (EN.Certificate.SharedKeys.v14609, maskMove45), (EN.Certificate.SharedKeys.v14740, maskMove55), (EN.Certificate.SharedKeys.v14973, maskMove46), (EN.Certificate.SharedKeys.v14740, maskMove60), (EN.Certificate.SharedKeys.v14973, maskMove47), (EN.Certificate.SharedKeys.v15208, maskMove56), (EN.Certificate.SharedKeys.v15370, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-571351) 33554432, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05751, maskMove0), (EN.Certificate.SharedKeys.v16385, maskMove61), (EN.Certificate.SharedKeys.v17213, maskMove62), (EN.Certificate.SharedKeys.v17213, maskMove63), (EN.Certificate.SharedKeys.v18809, maskMove64), (EN.Certificate.SharedKeys.v18346, maskMove65), (EN.Certificate.SharedKeys.v19303, maskMove66), (EN.Certificate.SharedKeys.v22454, maskMove67), (EN.Certificate.SharedKeys.v23139, maskMove68), (EN.Certificate.SharedKeys.v18346, maskMove69), (EN.Certificate.SharedKeys.v22454, maskMove70), (EN.Certificate.SharedKeys.v19303, maskMove71), (EN.Certificate.SharedKeys.v23139, maskMove72), (EN.Certificate.SharedKeys.v25727, maskMove73), (EN.Certificate.SharedKeys.v26396, maskMove74), (EN.Certificate.SharedKeys.v26396, maskMove75), (EN.Certificate.SharedKeys.v27260, maskMove76), (EN.Certificate.SharedKeys.v24615, maskMove2), (EN.Certificate.SharedKeys.v25036, maskMove4), (EN.Certificate.SharedKeys.v25036, maskMove77), (EN.Certificate.SharedKeys.v27383, maskMove78), (EN.Certificate.SharedKeys.v27704, maskMove10), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v28875, maskMove14), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v27704, maskMove79), (EN.Certificate.SharedKeys.v28875, maskMove20), (EN.Certificate.SharedKeys.v28046, maskMove80), (EN.Certificate.SharedKeys.v29606, maskMove24), (EN.Certificate.SharedKeys.v29878, maskMove26), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30182, maskMove30), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (699475) 67108864, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05750, maskMove81), (EN.Certificate.SharedKeys.v16987, maskMove82), (EN.Certificate.SharedKeys.v17213, maskMove62), (EN.Certificate.SharedKeys.v18689, maskMove83), (EN.Certificate.SharedKeys.v18809, maskMove64), (EN.Certificate.SharedKeys.v19155, maskMove84), (EN.Certificate.SharedKeys.v19303, maskMove66), (EN.Certificate.SharedKeys.v23032, maskMove85), (EN.Certificate.SharedKeys.v23139, maskMove68), (EN.Certificate.SharedKeys.v22291, maskMove86), (EN.Certificate.SharedKeys.v22454, maskMove70), (EN.Certificate.SharedKeys.v23032, maskMove87), (EN.Certificate.SharedKeys.v23139, maskMove72), (EN.Certificate.SharedKeys.v26329, maskMove88), (EN.Certificate.SharedKeys.v26396, maskMove74), (EN.Certificate.SharedKeys.v27209, maskMove89), (EN.Certificate.SharedKeys.v27260, maskMove76), (EN.Certificate.SharedKeys.v24959, maskMove3), (EN.Certificate.SharedKeys.v25036, maskMove4), (EN.Certificate.SharedKeys.v27354, maskMove7), (EN.Certificate.SharedKeys.v27383, maskMove78), (EN.Certificate.SharedKeys.v27979, maskMove11), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v29515, maskMove15), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v28797, maskMove19), (EN.Certificate.SharedKeys.v28875, maskMove20), (EN.Certificate.SharedKeys.v29515, maskMove23), (EN.Certificate.SharedKeys.v29606, maskMove24), (EN.Certificate.SharedKeys.v30091, maskMove27), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30250, maskMove31), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (699475) 67108864, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05750, maskMove81), (EN.Certificate.SharedKeys.v16987, maskMove82), (EN.Certificate.SharedKeys.v17213, maskMove62), (EN.Certificate.SharedKeys.v18689, maskMove83), (EN.Certificate.SharedKeys.v18809, maskMove64), (EN.Certificate.SharedKeys.v19155, maskMove84), (EN.Certificate.SharedKeys.v19303, maskMove66), (EN.Certificate.SharedKeys.v23032, maskMove85), (EN.Certificate.SharedKeys.v23139, maskMove68), (EN.Certificate.SharedKeys.v22291, maskMove86), (EN.Certificate.SharedKeys.v22454, maskMove70), (EN.Certificate.SharedKeys.v23032, maskMove87), (EN.Certificate.SharedKeys.v23139, maskMove72), (EN.Certificate.SharedKeys.v26329, maskMove88), (EN.Certificate.SharedKeys.v26396, maskMove74), (EN.Certificate.SharedKeys.v27209, maskMove89), (EN.Certificate.SharedKeys.v27260, maskMove76), (EN.Certificate.SharedKeys.v24959, maskMove3), (EN.Certificate.SharedKeys.v25036, maskMove4), (EN.Certificate.SharedKeys.v27354, maskMove7), (EN.Certificate.SharedKeys.v27383, maskMove78), (EN.Certificate.SharedKeys.v27979, maskMove11), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v29515, maskMove15), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v28797, maskMove19), (EN.Certificate.SharedKeys.v28875, maskMove20), (EN.Certificate.SharedKeys.v29515, maskMove23), (EN.Certificate.SharedKeys.v29606, maskMove24), (EN.Certificate.SharedKeys.v30091, maskMove27), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30250, maskMove31), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (674559) 67108864, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05749, maskMove81), (EN.Certificate.SharedKeys.v18158, maskMove90), (EN.Certificate.SharedKeys.v18346, maskMove65), (EN.Certificate.SharedKeys.v19155, maskMove84), (EN.Certificate.SharedKeys.v19303, maskMove66), (EN.Certificate.SharedKeys.v22291, maskMove91), (EN.Certificate.SharedKeys.v22454, maskMove67), (EN.Certificate.SharedKeys.v23032, maskMove85), (EN.Certificate.SharedKeys.v23139, maskMove68), (EN.Certificate.SharedKeys.v25696, maskMove92), (EN.Certificate.SharedKeys.v25727, maskMove73), (EN.Certificate.SharedKeys.v26329, maskMove88), (EN.Certificate.SharedKeys.v26396, maskMove74), (EN.Certificate.SharedKeys.v26329, maskMove93), (EN.Certificate.SharedKeys.v26396, maskMove75), (EN.Certificate.SharedKeys.v27209, maskMove89), (EN.Certificate.SharedKeys.v27260, maskMove76), (EN.Certificate.SharedKeys.v27648, maskMove9), (EN.Certificate.SharedKeys.v27704, maskMove10), (EN.Certificate.SharedKeys.v27979, maskMove11), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v28797, maskMove13), (EN.Certificate.SharedKeys.v28875, maskMove14), (EN.Certificate.SharedKeys.v29515, maskMove15), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v29832, maskMove25), (EN.Certificate.SharedKeys.v29878, maskMove26), (EN.Certificate.SharedKeys.v30091, maskMove27), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30091, maskMove29), (EN.Certificate.SharedKeys.v30182, maskMove30), (EN.Certificate.SharedKeys.v30250, maskMove31), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (674559) 67108864, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05749, maskMove81), (EN.Certificate.SharedKeys.v18158, maskMove90), (EN.Certificate.SharedKeys.v18346, maskMove65), (EN.Certificate.SharedKeys.v19155, maskMove84), (EN.Certificate.SharedKeys.v19303, maskMove66), (EN.Certificate.SharedKeys.v22291, maskMove91), (EN.Certificate.SharedKeys.v22454, maskMove67), (EN.Certificate.SharedKeys.v23032, maskMove85), (EN.Certificate.SharedKeys.v23139, maskMove68), (EN.Certificate.SharedKeys.v25696, maskMove92), (EN.Certificate.SharedKeys.v25727, maskMove73), (EN.Certificate.SharedKeys.v26329, maskMove88), (EN.Certificate.SharedKeys.v26396, maskMove74), (EN.Certificate.SharedKeys.v26329, maskMove93), (EN.Certificate.SharedKeys.v26396, maskMove75), (EN.Certificate.SharedKeys.v27209, maskMove89), (EN.Certificate.SharedKeys.v27260, maskMove76), (EN.Certificate.SharedKeys.v27648, maskMove9), (EN.Certificate.SharedKeys.v27704, maskMove10), (EN.Certificate.SharedKeys.v27979, maskMove11), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v28797, maskMove13), (EN.Certificate.SharedKeys.v28875, maskMove14), (EN.Certificate.SharedKeys.v29515, maskMove15), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v29832, maskMove25), (EN.Certificate.SharedKeys.v29878, maskMove26), (EN.Certificate.SharedKeys.v30091, maskMove27), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30091, maskMove29), (EN.Certificate.SharedKeys.v30182, maskMove30), (EN.Certificate.SharedKeys.v30250, maskMove31), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (148625) 33554432, #[(⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05748, maskMove0), (EN.Certificate.SharedKeys.v24531, maskMove1), (EN.Certificate.SharedKeys.v24615, maskMove2), (EN.Certificate.SharedKeys.v24959, maskMove3), (EN.Certificate.SharedKeys.v25036, maskMove4), (EN.Certificate.SharedKeys.v24959, maskMove5), (EN.Certificate.SharedKeys.v25036, maskMove77), (EN.Certificate.SharedKeys.v27354, maskMove7), (EN.Certificate.SharedKeys.v27383, maskMove78), (EN.Certificate.SharedKeys.v27648, maskMove9), (EN.Certificate.SharedKeys.v27704, maskMove10), (EN.Certificate.SharedKeys.v27979, maskMove11), (EN.Certificate.SharedKeys.v28046, maskMove12), (EN.Certificate.SharedKeys.v28797, maskMove13), (EN.Certificate.SharedKeys.v28875, maskMove14), (EN.Certificate.SharedKeys.v29515, maskMove15), (EN.Certificate.SharedKeys.v29606, maskMove16), (EN.Certificate.SharedKeys.v27648, maskMove17), (EN.Certificate.SharedKeys.v27704, maskMove79), (EN.Certificate.SharedKeys.v28797, maskMove19), (EN.Certificate.SharedKeys.v28875, maskMove20), (EN.Certificate.SharedKeys.v27979, maskMove21), (EN.Certificate.SharedKeys.v28046, maskMove80), (EN.Certificate.SharedKeys.v29515, maskMove23), (EN.Certificate.SharedKeys.v29606, maskMove24), (EN.Certificate.SharedKeys.v29832, maskMove25), (EN.Certificate.SharedKeys.v29878, maskMove26), (EN.Certificate.SharedKeys.v30091, maskMove27), (EN.Certificate.SharedKeys.v30182, maskMove28), (EN.Certificate.SharedKeys.v30091, maskMove29), (EN.Certificate.SharedKeys.v30182, maskMove30), (EN.Certificate.SharedKeys.v30250, maskMove31), (EN.Certificate.SharedKeys.v30286, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-46473) 33554432, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05758, maskMove0), (EN.Certificate.SharedKeys.v16386, maskMove61), (EN.Certificate.SharedKeys.v17214, maskMove62), (EN.Certificate.SharedKeys.v17220, maskMove63), (EN.Certificate.SharedKeys.v18810, maskMove64), (EN.Certificate.SharedKeys.v18348, maskMove65), (EN.Certificate.SharedKeys.v19304, maskMove66), (EN.Certificate.SharedKeys.v22455, maskMove67), (EN.Certificate.SharedKeys.v23140, maskMove68), (EN.Certificate.SharedKeys.v18360, maskMove69), (EN.Certificate.SharedKeys.v22462, maskMove70), (EN.Certificate.SharedKeys.v19318, maskMove71), (EN.Certificate.SharedKeys.v23146, maskMove72), (EN.Certificate.SharedKeys.v25729, maskMove73), (EN.Certificate.SharedKeys.v26397, maskMove74), (EN.Certificate.SharedKeys.v26405, maskMove75), (EN.Certificate.SharedKeys.v27261, maskMove76), (EN.Certificate.SharedKeys.v24610, maskMove2), (EN.Certificate.SharedKeys.v25035, maskMove94), (EN.Certificate.SharedKeys.v25036, maskMove6), (EN.Certificate.SharedKeys.v27383, maskMove95), (EN.Certificate.SharedKeys.v27703, maskMove10), (EN.Certificate.SharedKeys.v28045, maskMove12), (EN.Certificate.SharedKeys.v28876, maskMove14), (EN.Certificate.SharedKeys.v29607, maskMove16), (EN.Certificate.SharedKeys.v27711, maskMove79), (EN.Certificate.SharedKeys.v28884, maskMove20), (EN.Certificate.SharedKeys.v28054, maskMove80), (EN.Certificate.SharedKeys.v29616, maskMove24), (EN.Certificate.SharedKeys.v29879, maskMove26), (EN.Certificate.SharedKeys.v30183, maskMove28), (EN.Certificate.SharedKeys.v30192, maskMove30), (EN.Certificate.SharedKeys.v30287, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-159155) 67108864, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05757, maskMove0), (EN.Certificate.SharedKeys.v16988, maskMove82), (EN.Certificate.SharedKeys.v17214, maskMove62), (EN.Certificate.SharedKeys.v18690, maskMove83), (EN.Certificate.SharedKeys.v18810, maskMove64), (EN.Certificate.SharedKeys.v19156, maskMove84), (EN.Certificate.SharedKeys.v19304, maskMove66), (EN.Certificate.SharedKeys.v23033, maskMove85), (EN.Certificate.SharedKeys.v23140, maskMove68), (EN.Certificate.SharedKeys.v22299, maskMove86), (EN.Certificate.SharedKeys.v22462, maskMove70), (EN.Certificate.SharedKeys.v23041, maskMove87), (EN.Certificate.SharedKeys.v23146, maskMove72), (EN.Certificate.SharedKeys.v26330, maskMove88), (EN.Certificate.SharedKeys.v26397, maskMove74), (EN.Certificate.SharedKeys.v27210, maskMove89), (EN.Certificate.SharedKeys.v27261, maskMove76), (EN.Certificate.SharedKeys.v24951, maskMove3), (EN.Certificate.SharedKeys.v25035, maskMove94), (EN.Certificate.SharedKeys.v27348, maskMove7), (EN.Certificate.SharedKeys.v27383, maskMove95), (EN.Certificate.SharedKeys.v27978, maskMove11), (EN.Certificate.SharedKeys.v28045, maskMove12), (EN.Certificate.SharedKeys.v29516, maskMove15), (EN.Certificate.SharedKeys.v29607, maskMove16), (EN.Certificate.SharedKeys.v28806, maskMove19), (EN.Certificate.SharedKeys.v28884, maskMove20), (EN.Certificate.SharedKeys.v29525, maskMove23), (EN.Certificate.SharedKeys.v29616, maskMove24), (EN.Certificate.SharedKeys.v30092, maskMove27), (EN.Certificate.SharedKeys.v30183, maskMove28), (EN.Certificate.SharedKeys.v30251, maskMove31), (EN.Certificate.SharedKeys.v30287, maskMove32)]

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
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-690693) 33554432, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05756, maskMove0), (EN.Certificate.SharedKeys.v16994, maskMove96), (EN.Certificate.SharedKeys.v17220, maskMove63), (EN.Certificate.SharedKeys.v18690, maskMove83), (EN.Certificate.SharedKeys.v18810, maskMove64), (EN.Certificate.SharedKeys.v22292, maskMove91), (EN.Certificate.SharedKeys.v22455, maskMove67), (EN.Certificate.SharedKeys.v23033, maskMove85), (EN.Certificate.SharedKeys.v23140, maskMove68), (EN.Certificate.SharedKeys.v19171, maskMove97), (EN.Certificate.SharedKeys.v19318, maskMove71), (EN.Certificate.SharedKeys.v23041, maskMove87), (EN.Certificate.SharedKeys.v23146, maskMove72), (EN.Certificate.SharedKeys.v26347, maskMove93), (EN.Certificate.SharedKeys.v26405, maskMove75), (EN.Certificate.SharedKeys.v27210, maskMove89), (EN.Certificate.SharedKeys.v27261, maskMove76), (EN.Certificate.SharedKeys.v24952, maskMove5), (EN.Certificate.SharedKeys.v25036, maskMove6), (EN.Certificate.SharedKeys.v27348, maskMove7), (EN.Certificate.SharedKeys.v27383, maskMove95), (EN.Certificate.SharedKeys.v28798, maskMove13), (EN.Certificate.SharedKeys.v28876, maskMove14), (EN.Certificate.SharedKeys.v29516, maskMove15), (EN.Certificate.SharedKeys.v29607, maskMove16), (EN.Certificate.SharedKeys.v27996, maskMove21), (EN.Certificate.SharedKeys.v28054, maskMove80), (EN.Certificate.SharedKeys.v29525, maskMove23), (EN.Certificate.SharedKeys.v29616, maskMove24), (EN.Certificate.SharedKeys.v30101, maskMove29), (EN.Certificate.SharedKeys.v30192, maskMove30), (EN.Certificate.SharedKeys.v30251, maskMove31), (EN.Certificate.SharedKeys.v30287, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-931659) 67108864, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05755, maskMove0), (EN.Certificate.SharedKeys.v18159, maskMove90), (EN.Certificate.SharedKeys.v18348, maskMove65), (EN.Certificate.SharedKeys.v19156, maskMove84), (EN.Certificate.SharedKeys.v19304, maskMove66), (EN.Certificate.SharedKeys.v22292, maskMove91), (EN.Certificate.SharedKeys.v22455, maskMove67), (EN.Certificate.SharedKeys.v23033, maskMove85), (EN.Certificate.SharedKeys.v23140, maskMove68), (EN.Certificate.SharedKeys.v25699, maskMove92), (EN.Certificate.SharedKeys.v25729, maskMove73), (EN.Certificate.SharedKeys.v26330, maskMove88), (EN.Certificate.SharedKeys.v26397, maskMove74), (EN.Certificate.SharedKeys.v26347, maskMove93), (EN.Certificate.SharedKeys.v26405, maskMove75), (EN.Certificate.SharedKeys.v27210, maskMove89), (EN.Certificate.SharedKeys.v27261, maskMove76), (EN.Certificate.SharedKeys.v27647, maskMove9), (EN.Certificate.SharedKeys.v27703, maskMove10), (EN.Certificate.SharedKeys.v27978, maskMove11), (EN.Certificate.SharedKeys.v28045, maskMove12), (EN.Certificate.SharedKeys.v28798, maskMove13), (EN.Certificate.SharedKeys.v28876, maskMove14), (EN.Certificate.SharedKeys.v29516, maskMove15), (EN.Certificate.SharedKeys.v29607, maskMove16), (EN.Certificate.SharedKeys.v29833, maskMove25), (EN.Certificate.SharedKeys.v29879, maskMove26), (EN.Certificate.SharedKeys.v30092, maskMove27), (EN.Certificate.SharedKeys.v30183, maskMove28), (EN.Certificate.SharedKeys.v30101, maskMove29), (EN.Certificate.SharedKeys.v30192, maskMove30), (EN.Certificate.SharedKeys.v30251, maskMove31), (EN.Certificate.SharedKeys.v30287, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows06160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06176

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
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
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
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1600621) 67108864, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05754, maskMove0), (EN.Certificate.SharedKeys.v18180, maskMove1), (EN.Certificate.SharedKeys.v18360, maskMove2), (EN.Certificate.SharedKeys.v22299, maskMove3), (EN.Certificate.SharedKeys.v22462, maskMove4), (EN.Certificate.SharedKeys.v19171, maskMove5), (EN.Certificate.SharedKeys.v19318, maskMove6), (EN.Certificate.SharedKeys.v23041, maskMove7), (EN.Certificate.SharedKeys.v23146, maskMove8), (EN.Certificate.SharedKeys.v25699, maskMove9), (EN.Certificate.SharedKeys.v25729, maskMove10), (EN.Certificate.SharedKeys.v26330, maskMove11), (EN.Certificate.SharedKeys.v26397, maskMove12), (EN.Certificate.SharedKeys.v26347, maskMove13), (EN.Certificate.SharedKeys.v26405, maskMove14), (EN.Certificate.SharedKeys.v27210, maskMove15), (EN.Certificate.SharedKeys.v27261, maskMove16), (EN.Certificate.SharedKeys.v27663, maskMove17), (EN.Certificate.SharedKeys.v27711, maskMove18), (EN.Certificate.SharedKeys.v28806, maskMove19), (EN.Certificate.SharedKeys.v28884, maskMove20), (EN.Certificate.SharedKeys.v27996, maskMove21), (EN.Certificate.SharedKeys.v28054, maskMove22), (EN.Certificate.SharedKeys.v29525, maskMove23), (EN.Certificate.SharedKeys.v29616, maskMove24), (EN.Certificate.SharedKeys.v29833, maskMove25), (EN.Certificate.SharedKeys.v29879, maskMove26), (EN.Certificate.SharedKeys.v30092, maskMove27), (EN.Certificate.SharedKeys.v30183, maskMove28), (EN.Certificate.SharedKeys.v30101, maskMove29), (EN.Certificate.SharedKeys.v30192, maskMove30), (EN.Certificate.SharedKeys.v30251, maskMove31), (EN.Certificate.SharedKeys.v30287, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (483151) 33554432, #[(⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05753, maskMove0), (EN.Certificate.SharedKeys.v24526, maskMove33), (EN.Certificate.SharedKeys.v24610, maskMove34), (EN.Certificate.SharedKeys.v24951, maskMove35), (EN.Certificate.SharedKeys.v25035, maskMove36), (EN.Certificate.SharedKeys.v24952, maskMove37), (EN.Certificate.SharedKeys.v25036, maskMove38), (EN.Certificate.SharedKeys.v27348, maskMove39), (EN.Certificate.SharedKeys.v27383, maskMove40), (EN.Certificate.SharedKeys.v27647, maskMove41), (EN.Certificate.SharedKeys.v27703, maskMove42), (EN.Certificate.SharedKeys.v27978, maskMove43), (EN.Certificate.SharedKeys.v28045, maskMove44), (EN.Certificate.SharedKeys.v28798, maskMove45), (EN.Certificate.SharedKeys.v28876, maskMove46), (EN.Certificate.SharedKeys.v29516, maskMove47), (EN.Certificate.SharedKeys.v29607, maskMove48), (EN.Certificate.SharedKeys.v27663, maskMove17), (EN.Certificate.SharedKeys.v27711, maskMove18), (EN.Certificate.SharedKeys.v28806, maskMove19), (EN.Certificate.SharedKeys.v28884, maskMove20), (EN.Certificate.SharedKeys.v27996, maskMove21), (EN.Certificate.SharedKeys.v28054, maskMove22), (EN.Certificate.SharedKeys.v29525, maskMove23), (EN.Certificate.SharedKeys.v29616, maskMove24), (EN.Certificate.SharedKeys.v29833, maskMove25), (EN.Certificate.SharedKeys.v29879, maskMove26), (EN.Certificate.SharedKeys.v30092, maskMove27), (EN.Certificate.SharedKeys.v30183, maskMove28), (EN.Certificate.SharedKeys.v30101, maskMove29), (EN.Certificate.SharedKeys.v30192, maskMove30), (EN.Certificate.SharedKeys.v30251, maskMove31), (EN.Certificate.SharedKeys.v30287, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1726643) 33554432, #[(⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02978, maskMove49), (EN.Certificate.SharedKeys.v05765, maskMove0), (EN.Certificate.SharedKeys.v07967, maskMove50), (EN.Certificate.SharedKeys.v08000, maskMove51), (EN.Certificate.SharedKeys.v10843, maskMove52), (EN.Certificate.SharedKeys.v10104, maskMove53), (EN.Certificate.SharedKeys.v11326, maskMove54), (EN.Certificate.SharedKeys.v13259, maskMove55), (EN.Certificate.SharedKeys.v14189, maskMove56), (EN.Certificate.SharedKeys.v10170, maskMove57), (EN.Certificate.SharedKeys.v13299, maskMove58), (EN.Certificate.SharedKeys.v11407, maskMove59), (EN.Certificate.SharedKeys.v14221, maskMove60), (EN.Certificate.SharedKeys.v14633, maskMove61), (EN.Certificate.SharedKeys.v14987, maskMove62), (EN.Certificate.SharedKeys.v15032, maskMove63), (EN.Certificate.SharedKeys.v15387, maskMove64)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-568541) 33554432, #[(⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02977, maskMove49), (EN.Certificate.SharedKeys.v06492, maskMove65), (EN.Certificate.SharedKeys.v07967, maskMove50), (EN.Certificate.SharedKeys.v10244, maskMove66), (EN.Certificate.SharedKeys.v10843, maskMove52), (EN.Certificate.SharedKeys.v10500, maskMove67), (EN.Certificate.SharedKeys.v11326, maskMove54), (EN.Certificate.SharedKeys.v13692, maskMove68), (EN.Certificate.SharedKeys.v14189, maskMove56), (EN.Certificate.SharedKeys.v12700, maskMove69), (EN.Certificate.SharedKeys.v13299, maskMove58), (EN.Certificate.SharedKeys.v13699, maskMove70), (EN.Certificate.SharedKeys.v14221, maskMove60), (EN.Certificate.SharedKeys.v14751, maskMove71), (EN.Certificate.SharedKeys.v14987, maskMove62), (EN.Certificate.SharedKeys.v15225, maskMove72), (EN.Certificate.SharedKeys.v15387, maskMove64)]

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
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-505229) 67108864, #[(⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02976, maskMove49), (EN.Certificate.SharedKeys.v06499, maskMove73), (EN.Certificate.SharedKeys.v08000, maskMove51), (EN.Certificate.SharedKeys.v10244, maskMove66), (EN.Certificate.SharedKeys.v10843, maskMove52), (EN.Certificate.SharedKeys.v12688, maskMove74), (EN.Certificate.SharedKeys.v13259, maskMove55), (EN.Certificate.SharedKeys.v13692, maskMove68), (EN.Certificate.SharedKeys.v14189, maskMove56), (EN.Certificate.SharedKeys.v10514, maskMove75), (EN.Certificate.SharedKeys.v11407, maskMove59), (EN.Certificate.SharedKeys.v13699, maskMove70), (EN.Certificate.SharedKeys.v14221, maskMove60), (EN.Certificate.SharedKeys.v14836, maskMove76), (EN.Certificate.SharedKeys.v15032, maskMove63), (EN.Certificate.SharedKeys.v15225, maskMove72), (EN.Certificate.SharedKeys.v15387, maskMove64)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-158193) 2097152, #[(⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02975, maskMove49), (EN.Certificate.SharedKeys.v08703, maskMove77), (EN.Certificate.SharedKeys.v10104, maskMove53), (EN.Certificate.SharedKeys.v10500, maskMove67), (EN.Certificate.SharedKeys.v11326, maskMove54), (EN.Certificate.SharedKeys.v12688, maskMove74), (EN.Certificate.SharedKeys.v13259, maskMove55), (EN.Certificate.SharedKeys.v13692, maskMove68), (EN.Certificate.SharedKeys.v14189, maskMove56), (EN.Certificate.SharedKeys.v13516, maskMove78), (EN.Certificate.SharedKeys.v14633, maskMove61), (EN.Certificate.SharedKeys.v14751, maskMove71), (EN.Certificate.SharedKeys.v14987, maskMove62), (EN.Certificate.SharedKeys.v14836, maskMove76), (EN.Certificate.SharedKeys.v15032, maskMove63), (EN.Certificate.SharedKeys.v15225, maskMove72), (EN.Certificate.SharedKeys.v15387, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1064503) 67108864, #[(⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02974, maskMove49), (EN.Certificate.SharedKeys.v08878, maskMove79), (EN.Certificate.SharedKeys.v10170, maskMove57), (EN.Certificate.SharedKeys.v12700, maskMove69), (EN.Certificate.SharedKeys.v13299, maskMove58), (EN.Certificate.SharedKeys.v10514, maskMove75), (EN.Certificate.SharedKeys.v11407, maskMove59), (EN.Certificate.SharedKeys.v13699, maskMove70), (EN.Certificate.SharedKeys.v14221, maskMove60), (EN.Certificate.SharedKeys.v13516, maskMove78), (EN.Certificate.SharedKeys.v14633, maskMove61), (EN.Certificate.SharedKeys.v14751, maskMove71), (EN.Certificate.SharedKeys.v14987, maskMove62), (EN.Certificate.SharedKeys.v14836, maskMove76), (EN.Certificate.SharedKeys.v15032, maskMove63), (EN.Certificate.SharedKeys.v15225, maskMove72), (EN.Certificate.SharedKeys.v15387, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1192915) 33554432, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05765, maskMove0), (EN.Certificate.SharedKeys.v16387, maskMove80), (EN.Certificate.SharedKeys.v17215, maskMove81), (EN.Certificate.SharedKeys.v17221, maskMove82), (EN.Certificate.SharedKeys.v18811, maskMove83), (EN.Certificate.SharedKeys.v18351, maskMove84), (EN.Certificate.SharedKeys.v19305, maskMove85), (EN.Certificate.SharedKeys.v22456, maskMove86), (EN.Certificate.SharedKeys.v23141, maskMove87), (EN.Certificate.SharedKeys.v18363, maskMove2), (EN.Certificate.SharedKeys.v22463, maskMove4), (EN.Certificate.SharedKeys.v19319, maskMove6), (EN.Certificate.SharedKeys.v23147, maskMove8), (EN.Certificate.SharedKeys.v25732, maskMove88), (EN.Certificate.SharedKeys.v26399, maskMove12), (EN.Certificate.SharedKeys.v26407, maskMove14), (EN.Certificate.SharedKeys.v27266, maskMove16), (EN.Certificate.SharedKeys.v24616, maskMove34), (EN.Certificate.SharedKeys.v25038, maskMove89), (EN.Certificate.SharedKeys.v25043, maskMove38), (EN.Certificate.SharedKeys.v27385, maskMove90), (EN.Certificate.SharedKeys.v27705, maskMove42), (EN.Certificate.SharedKeys.v28048, maskMove44), (EN.Certificate.SharedKeys.v28880, maskMove46), (EN.Certificate.SharedKeys.v29612, maskMove48), (EN.Certificate.SharedKeys.v27714, maskMove91), (EN.Certificate.SharedKeys.v28888, maskMove20), (EN.Certificate.SharedKeys.v28058, maskMove92), (EN.Certificate.SharedKeys.v29621, maskMove24), (EN.Certificate.SharedKeys.v29883, maskMove26), (EN.Certificate.SharedKeys.v30188, maskMove28), (EN.Certificate.SharedKeys.v30197, maskMove30), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2016049) 67108864, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05764, maskMove0), (EN.Certificate.SharedKeys.v16989, maskMove93), (EN.Certificate.SharedKeys.v17215, maskMove81), (EN.Certificate.SharedKeys.v18691, maskMove94), (EN.Certificate.SharedKeys.v18811, maskMove83), (EN.Certificate.SharedKeys.v19157, maskMove95), (EN.Certificate.SharedKeys.v19305, maskMove85), (EN.Certificate.SharedKeys.v23034, maskMove96), (EN.Certificate.SharedKeys.v23141, maskMove87), (EN.Certificate.SharedKeys.v22300, maskMove3), (EN.Certificate.SharedKeys.v22463, maskMove4), (EN.Certificate.SharedKeys.v23042, maskMove7), (EN.Certificate.SharedKeys.v23147, maskMove8), (EN.Certificate.SharedKeys.v26332, maskMove11), (EN.Certificate.SharedKeys.v26399, maskMove12), (EN.Certificate.SharedKeys.v27215, maskMove15), (EN.Certificate.SharedKeys.v27266, maskMove16), (EN.Certificate.SharedKeys.v24960, maskMove35), (EN.Certificate.SharedKeys.v25038, maskMove89), (EN.Certificate.SharedKeys.v27355, maskMove39), (EN.Certificate.SharedKeys.v27385, maskMove90), (EN.Certificate.SharedKeys.v27981, maskMove43), (EN.Certificate.SharedKeys.v28048, maskMove44), (EN.Certificate.SharedKeys.v29521, maskMove47), (EN.Certificate.SharedKeys.v29612, maskMove48), (EN.Certificate.SharedKeys.v28810, maskMove19), (EN.Certificate.SharedKeys.v28888, maskMove20), (EN.Certificate.SharedKeys.v29530, maskMove23), (EN.Certificate.SharedKeys.v29621, maskMove24), (EN.Certificate.SharedKeys.v30097, maskMove27), (EN.Certificate.SharedKeys.v30188, maskMove28), (EN.Certificate.SharedKeys.v30255, maskMove31), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-7039) 33554432, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05763, maskMove0), (EN.Certificate.SharedKeys.v16995, maskMove97), (EN.Certificate.SharedKeys.v17221, maskMove82), (EN.Certificate.SharedKeys.v18691, maskMove94), (EN.Certificate.SharedKeys.v18811, maskMove83), (EN.Certificate.SharedKeys.v22293, maskMove98), (EN.Certificate.SharedKeys.v22456, maskMove86), (EN.Certificate.SharedKeys.v23034, maskMove96), (EN.Certificate.SharedKeys.v23141, maskMove87), (EN.Certificate.SharedKeys.v19172, maskMove5), (EN.Certificate.SharedKeys.v19319, maskMove6), (EN.Certificate.SharedKeys.v23042, maskMove7), (EN.Certificate.SharedKeys.v23147, maskMove8), (EN.Certificate.SharedKeys.v26349, maskMove13), (EN.Certificate.SharedKeys.v26407, maskMove14), (EN.Certificate.SharedKeys.v27215, maskMove15), (EN.Certificate.SharedKeys.v27266, maskMove16), (EN.Certificate.SharedKeys.v24966, maskMove37), (EN.Certificate.SharedKeys.v25043, maskMove38), (EN.Certificate.SharedKeys.v27355, maskMove39), (EN.Certificate.SharedKeys.v27385, maskMove90), (EN.Certificate.SharedKeys.v28802, maskMove45), (EN.Certificate.SharedKeys.v28880, maskMove46), (EN.Certificate.SharedKeys.v29521, maskMove47), (EN.Certificate.SharedKeys.v29612, maskMove48), (EN.Certificate.SharedKeys.v28005, maskMove21), (EN.Certificate.SharedKeys.v28058, maskMove92), (EN.Certificate.SharedKeys.v29530, maskMove23), (EN.Certificate.SharedKeys.v29621, maskMove24), (EN.Certificate.SharedKeys.v30106, maskMove29), (EN.Certificate.SharedKeys.v30197, maskMove30), (EN.Certificate.SharedKeys.v30255, maskMove31), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-962745) 16777216, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05762, maskMove0), (EN.Certificate.SharedKeys.v18162, maskMove99), (EN.Certificate.SharedKeys.v18351, maskMove84), (EN.Certificate.SharedKeys.v19157, maskMove95), (EN.Certificate.SharedKeys.v19305, maskMove85), (EN.Certificate.SharedKeys.v22293, maskMove98), (EN.Certificate.SharedKeys.v22456, maskMove86), (EN.Certificate.SharedKeys.v23034, maskMove96), (EN.Certificate.SharedKeys.v23141, maskMove87), (EN.Certificate.SharedKeys.v25704, maskMove9), (EN.Certificate.SharedKeys.v25732, maskMove88), (EN.Certificate.SharedKeys.v26332, maskMove11), (EN.Certificate.SharedKeys.v26399, maskMove12), (EN.Certificate.SharedKeys.v26349, maskMove13), (EN.Certificate.SharedKeys.v26407, maskMove14), (EN.Certificate.SharedKeys.v27215, maskMove15), (EN.Certificate.SharedKeys.v27266, maskMove16), (EN.Certificate.SharedKeys.v27649, maskMove41), (EN.Certificate.SharedKeys.v27705, maskMove42), (EN.Certificate.SharedKeys.v27981, maskMove43), (EN.Certificate.SharedKeys.v28048, maskMove44), (EN.Certificate.SharedKeys.v28802, maskMove45), (EN.Certificate.SharedKeys.v28880, maskMove46), (EN.Certificate.SharedKeys.v29521, maskMove47), (EN.Certificate.SharedKeys.v29612, maskMove48), (EN.Certificate.SharedKeys.v29837, maskMove25), (EN.Certificate.SharedKeys.v29883, maskMove26), (EN.Certificate.SharedKeys.v30097, maskMove27), (EN.Certificate.SharedKeys.v30188, maskMove28), (EN.Certificate.SharedKeys.v30106, maskMove29), (EN.Certificate.SharedKeys.v30197, maskMove30), (EN.Certificate.SharedKeys.v30255, maskMove31), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3604405) 67108864, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05761, maskMove0), (EN.Certificate.SharedKeys.v18183, maskMove1), (EN.Certificate.SharedKeys.v18363, maskMove2), (EN.Certificate.SharedKeys.v22300, maskMove3), (EN.Certificate.SharedKeys.v22463, maskMove4), (EN.Certificate.SharedKeys.v19172, maskMove5), (EN.Certificate.SharedKeys.v19319, maskMove6), (EN.Certificate.SharedKeys.v23042, maskMove7), (EN.Certificate.SharedKeys.v23147, maskMove8), (EN.Certificate.SharedKeys.v25704, maskMove9), (EN.Certificate.SharedKeys.v25732, maskMove88), (EN.Certificate.SharedKeys.v26332, maskMove11), (EN.Certificate.SharedKeys.v26399, maskMove12), (EN.Certificate.SharedKeys.v26349, maskMove13), (EN.Certificate.SharedKeys.v26407, maskMove14), (EN.Certificate.SharedKeys.v27215, maskMove15), (EN.Certificate.SharedKeys.v27266, maskMove16), (EN.Certificate.SharedKeys.v27670, maskMove17), (EN.Certificate.SharedKeys.v27714, maskMove91), (EN.Certificate.SharedKeys.v28810, maskMove19), (EN.Certificate.SharedKeys.v28888, maskMove20), (EN.Certificate.SharedKeys.v28005, maskMove21), (EN.Certificate.SharedKeys.v28058, maskMove92), (EN.Certificate.SharedKeys.v29530, maskMove23), (EN.Certificate.SharedKeys.v29621, maskMove24), (EN.Certificate.SharedKeys.v29837, maskMove25), (EN.Certificate.SharedKeys.v29883, maskMove26), (EN.Certificate.SharedKeys.v30097, maskMove27), (EN.Certificate.SharedKeys.v30188, maskMove28), (EN.Certificate.SharedKeys.v30106, maskMove29), (EN.Certificate.SharedKeys.v30197, maskMove30), (EN.Certificate.SharedKeys.v30255, maskMove31), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1734799) 67108864, #[(⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05760, maskMove0), (EN.Certificate.SharedKeys.v24532, maskMove33), (EN.Certificate.SharedKeys.v24616, maskMove34), (EN.Certificate.SharedKeys.v24960, maskMove35), (EN.Certificate.SharedKeys.v25038, maskMove89), (EN.Certificate.SharedKeys.v24966, maskMove37), (EN.Certificate.SharedKeys.v25043, maskMove38), (EN.Certificate.SharedKeys.v27355, maskMove39), (EN.Certificate.SharedKeys.v27385, maskMove90), (EN.Certificate.SharedKeys.v27649, maskMove41), (EN.Certificate.SharedKeys.v27705, maskMove42), (EN.Certificate.SharedKeys.v27981, maskMove43), (EN.Certificate.SharedKeys.v28048, maskMove44), (EN.Certificate.SharedKeys.v28802, maskMove45), (EN.Certificate.SharedKeys.v28880, maskMove46), (EN.Certificate.SharedKeys.v29521, maskMove47), (EN.Certificate.SharedKeys.v29612, maskMove48), (EN.Certificate.SharedKeys.v27670, maskMove17), (EN.Certificate.SharedKeys.v27714, maskMove91), (EN.Certificate.SharedKeys.v28810, maskMove19), (EN.Certificate.SharedKeys.v28888, maskMove20), (EN.Certificate.SharedKeys.v28005, maskMove21), (EN.Certificate.SharedKeys.v28058, maskMove92), (EN.Certificate.SharedKeys.v29530, maskMove23), (EN.Certificate.SharedKeys.v29621, maskMove24), (EN.Certificate.SharedKeys.v29837, maskMove25), (EN.Certificate.SharedKeys.v29883, maskMove26), (EN.Certificate.SharedKeys.v30097, maskMove27), (EN.Certificate.SharedKeys.v30188, maskMove28), (EN.Certificate.SharedKeys.v30106, maskMove29), (EN.Certificate.SharedKeys.v30197, maskMove30), (EN.Certificate.SharedKeys.v30255, maskMove31), (EN.Certificate.SharedKeys.v30291, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3240567) 67108864, #[(⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02999, maskMove49), (EN.Certificate.SharedKeys.v05772, maskMove0), (EN.Certificate.SharedKeys.v07974, maskMove50), (EN.Certificate.SharedKeys.v08021, maskMove51), (EN.Certificate.SharedKeys.v10857, maskMove52), (EN.Certificate.SharedKeys.v10111, maskMove53), (EN.Certificate.SharedKeys.v11332, maskMove54), (EN.Certificate.SharedKeys.v13266, maskMove55), (EN.Certificate.SharedKeys.v14195, maskMove56), (EN.Certificate.SharedKeys.v10156, maskMove57), (EN.Certificate.SharedKeys.v13312, maskMove58), (EN.Certificate.SharedKeys.v11420, maskMove59), (EN.Certificate.SharedKeys.v14240, maskMove60), (EN.Certificate.SharedKeys.v14626, maskMove100), (EN.Certificate.SharedKeys.v14994, maskMove62), (EN.Certificate.SharedKeys.v15044, maskMove63), (EN.Certificate.SharedKeys.v15394, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-133087) 33554432, #[(⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02998, maskMove49), (EN.Certificate.SharedKeys.v06534, maskMove65), (EN.Certificate.SharedKeys.v07974, maskMove50), (EN.Certificate.SharedKeys.v10270, maskMove101), (EN.Certificate.SharedKeys.v10857, maskMove52), (EN.Certificate.SharedKeys.v10591, maskMove67), (EN.Certificate.SharedKeys.v11332, maskMove54), (EN.Certificate.SharedKeys.v13747, maskMove102), (EN.Certificate.SharedKeys.v14195, maskMove56), (EN.Certificate.SharedKeys.v12636, maskMove69), (EN.Certificate.SharedKeys.v13312, maskMove58), (EN.Certificate.SharedKeys.v13794, maskMove103), (EN.Certificate.SharedKeys.v14240, maskMove60), (EN.Certificate.SharedKeys.v14758, maskMove71), (EN.Certificate.SharedKeys.v14994, maskMove62), (EN.Certificate.SharedKeys.v15232, maskMove72), (EN.Certificate.SharedKeys.v15394, maskMove64)]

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
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1147295) 67108864, #[(⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02997, maskMove49), (EN.Certificate.SharedKeys.v06646, maskMove73), (EN.Certificate.SharedKeys.v08021, maskMove51), (EN.Certificate.SharedKeys.v10270, maskMove101), (EN.Certificate.SharedKeys.v10857, maskMove52), (EN.Certificate.SharedKeys.v12695, maskMove104), (EN.Certificate.SharedKeys.v13266, maskMove55), (EN.Certificate.SharedKeys.v13747, maskMove102), (EN.Certificate.SharedKeys.v14195, maskMove56), (EN.Certificate.SharedKeys.v10696, maskMove75), (EN.Certificate.SharedKeys.v11420, maskMove59), (EN.Certificate.SharedKeys.v13794, maskMove103), (EN.Certificate.SharedKeys.v14240, maskMove60), (EN.Certificate.SharedKeys.v14857, maskMove105), (EN.Certificate.SharedKeys.v15044, maskMove63), (EN.Certificate.SharedKeys.v15232, maskMove72), (EN.Certificate.SharedKeys.v15394, maskMove64)]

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

end EN.Certificate.ReplayDegreeRows.Rows06176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06192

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
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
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
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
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
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706367
  destination := 44863
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707391
  destination := 44927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722751
  destination := 44927
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723775
  destination := 45055
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707359
  destination := 44926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723743
  destination := 45054
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722719
  destination := 44926
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706335
  destination := 44862
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050975
  destination := 42103
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1506143) 16777216, #[(⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02996, maskMove0), (EN.Certificate.SharedKeys.v08710, maskMove1), (EN.Certificate.SharedKeys.v10111, maskMove2), (EN.Certificate.SharedKeys.v10591, maskMove3), (EN.Certificate.SharedKeys.v11332, maskMove4), (EN.Certificate.SharedKeys.v12695, maskMove5), (EN.Certificate.SharedKeys.v13266, maskMove6), (EN.Certificate.SharedKeys.v13747, maskMove7), (EN.Certificate.SharedKeys.v14195, maskMove8), (EN.Certificate.SharedKeys.v13488, maskMove9), (EN.Certificate.SharedKeys.v14626, maskMove10), (EN.Certificate.SharedKeys.v14758, maskMove11), (EN.Certificate.SharedKeys.v14994, maskMove12), (EN.Certificate.SharedKeys.v14857, maskMove13), (EN.Certificate.SharedKeys.v15044, maskMove14), (EN.Certificate.SharedKeys.v15232, maskMove15), (EN.Certificate.SharedKeys.v15394, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-487535) 33554432, #[(⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02995, maskMove0), (EN.Certificate.SharedKeys.v08745, maskMove17), (EN.Certificate.SharedKeys.v10156, maskMove18), (EN.Certificate.SharedKeys.v12636, maskMove19), (EN.Certificate.SharedKeys.v13312, maskMove20), (EN.Certificate.SharedKeys.v10696, maskMove21), (EN.Certificate.SharedKeys.v11420, maskMove22), (EN.Certificate.SharedKeys.v13794, maskMove23), (EN.Certificate.SharedKeys.v14240, maskMove24), (EN.Certificate.SharedKeys.v13488, maskMove9), (EN.Certificate.SharedKeys.v14626, maskMove10), (EN.Certificate.SharedKeys.v14758, maskMove11), (EN.Certificate.SharedKeys.v14994, maskMove12), (EN.Certificate.SharedKeys.v14857, maskMove13), (EN.Certificate.SharedKeys.v15044, maskMove14), (EN.Certificate.SharedKeys.v15232, maskMove15), (EN.Certificate.SharedKeys.v15394, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (17475) 8388608, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05772, maskMove25), (EN.Certificate.SharedKeys.v16388, maskMove26), (EN.Certificate.SharedKeys.v17216, maskMove27), (EN.Certificate.SharedKeys.v17224, maskMove28), (EN.Certificate.SharedKeys.v18813, maskMove29), (EN.Certificate.SharedKeys.v18352, maskMove30), (EN.Certificate.SharedKeys.v19306, maskMove31), (EN.Certificate.SharedKeys.v22457, maskMove32), (EN.Certificate.SharedKeys.v23142, maskMove33), (EN.Certificate.SharedKeys.v18361, maskMove34), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v19321, maskMove36), (EN.Certificate.SharedKeys.v23150, maskMove37), (EN.Certificate.SharedKeys.v25731, maskMove38), (EN.Certificate.SharedKeys.v26400, maskMove39), (EN.Certificate.SharedKeys.v26409, maskMove40), (EN.Certificate.SharedKeys.v27267, maskMove41), (EN.Certificate.SharedKeys.v24617, maskMove42), (EN.Certificate.SharedKeys.v25039, maskMove43), (EN.Certificate.SharedKeys.v25045, maskMove44), (EN.Certificate.SharedKeys.v27386, maskMove45), (EN.Certificate.SharedKeys.v27706, maskMove46), (EN.Certificate.SharedKeys.v28049, maskMove47), (EN.Certificate.SharedKeys.v28881, maskMove48), (EN.Certificate.SharedKeys.v29613, maskMove49), (EN.Certificate.SharedKeys.v27716, maskMove50), (EN.Certificate.SharedKeys.v28890, maskMove51), (EN.Certificate.SharedKeys.v28060, maskMove52), (EN.Certificate.SharedKeys.v29623, maskMove53), (EN.Certificate.SharedKeys.v29884, maskMove54), (EN.Certificate.SharedKeys.v30189, maskMove55), (EN.Certificate.SharedKeys.v30199, maskMove56), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (57739) 4194304, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05771, maskMove25), (EN.Certificate.SharedKeys.v16990, maskMove58), (EN.Certificate.SharedKeys.v17216, maskMove27), (EN.Certificate.SharedKeys.v18693, maskMove59), (EN.Certificate.SharedKeys.v18813, maskMove29), (EN.Certificate.SharedKeys.v19159, maskMove60), (EN.Certificate.SharedKeys.v19306, maskMove31), (EN.Certificate.SharedKeys.v23036, maskMove61), (EN.Certificate.SharedKeys.v23142, maskMove33), (EN.Certificate.SharedKeys.v22302, maskMove62), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v23046, maskMove63), (EN.Certificate.SharedKeys.v23150, maskMove37), (EN.Certificate.SharedKeys.v26333, maskMove64), (EN.Certificate.SharedKeys.v26400, maskMove39), (EN.Certificate.SharedKeys.v27216, maskMove65), (EN.Certificate.SharedKeys.v27267, maskMove41), (EN.Certificate.SharedKeys.v24962, maskMove66), (EN.Certificate.SharedKeys.v25039, maskMove43), (EN.Certificate.SharedKeys.v27357, maskMove67), (EN.Certificate.SharedKeys.v27386, maskMove45), (EN.Certificate.SharedKeys.v27982, maskMove68), (EN.Certificate.SharedKeys.v28049, maskMove47), (EN.Certificate.SharedKeys.v29522, maskMove69), (EN.Certificate.SharedKeys.v29613, maskMove49), (EN.Certificate.SharedKeys.v28812, maskMove70), (EN.Certificate.SharedKeys.v28890, maskMove51), (EN.Certificate.SharedKeys.v29532, maskMove71), (EN.Certificate.SharedKeys.v29623, maskMove53), (EN.Certificate.SharedKeys.v30098, maskMove72), (EN.Certificate.SharedKeys.v30189, maskMove55), (EN.Certificate.SharedKeys.v30256, maskMove73), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-73315) 33554432, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05770, maskMove25), (EN.Certificate.SharedKeys.v16998, maskMove74), (EN.Certificate.SharedKeys.v17224, maskMove28), (EN.Certificate.SharedKeys.v18693, maskMove59), (EN.Certificate.SharedKeys.v18813, maskMove29), (EN.Certificate.SharedKeys.v22294, maskMove75), (EN.Certificate.SharedKeys.v22457, maskMove32), (EN.Certificate.SharedKeys.v23036, maskMove61), (EN.Certificate.SharedKeys.v23142, maskMove33), (EN.Certificate.SharedKeys.v19175, maskMove76), (EN.Certificate.SharedKeys.v19321, maskMove36), (EN.Certificate.SharedKeys.v23046, maskMove63), (EN.Certificate.SharedKeys.v23150, maskMove37), (EN.Certificate.SharedKeys.v26353, maskMove77), (EN.Certificate.SharedKeys.v26409, maskMove40), (EN.Certificate.SharedKeys.v27216, maskMove65), (EN.Certificate.SharedKeys.v27267, maskMove41), (EN.Certificate.SharedKeys.v24969, maskMove78), (EN.Certificate.SharedKeys.v25045, maskMove44), (EN.Certificate.SharedKeys.v27357, maskMove67), (EN.Certificate.SharedKeys.v27386, maskMove45), (EN.Certificate.SharedKeys.v28803, maskMove79), (EN.Certificate.SharedKeys.v28881, maskMove48), (EN.Certificate.SharedKeys.v29522, maskMove69), (EN.Certificate.SharedKeys.v29613, maskMove49), (EN.Certificate.SharedKeys.v28009, maskMove80), (EN.Certificate.SharedKeys.v28060, maskMove52), (EN.Certificate.SharedKeys.v29532, maskMove71), (EN.Certificate.SharedKeys.v29623, maskMove53), (EN.Certificate.SharedKeys.v30108, maskMove81), (EN.Certificate.SharedKeys.v30199, maskMove56), (EN.Certificate.SharedKeys.v30256, maskMove73), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (23481) 33554432, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05769, maskMove25), (EN.Certificate.SharedKeys.v18163, maskMove82), (EN.Certificate.SharedKeys.v18352, maskMove30), (EN.Certificate.SharedKeys.v19159, maskMove60), (EN.Certificate.SharedKeys.v19306, maskMove31), (EN.Certificate.SharedKeys.v22294, maskMove75), (EN.Certificate.SharedKeys.v22457, maskMove32), (EN.Certificate.SharedKeys.v23036, maskMove61), (EN.Certificate.SharedKeys.v23142, maskMove33), (EN.Certificate.SharedKeys.v25702, maskMove83), (EN.Certificate.SharedKeys.v25731, maskMove38), (EN.Certificate.SharedKeys.v26333, maskMove64), (EN.Certificate.SharedKeys.v26400, maskMove39), (EN.Certificate.SharedKeys.v26353, maskMove77), (EN.Certificate.SharedKeys.v26409, maskMove40), (EN.Certificate.SharedKeys.v27216, maskMove65), (EN.Certificate.SharedKeys.v27267, maskMove41), (EN.Certificate.SharedKeys.v27650, maskMove84), (EN.Certificate.SharedKeys.v27706, maskMove46), (EN.Certificate.SharedKeys.v27982, maskMove68), (EN.Certificate.SharedKeys.v28049, maskMove47), (EN.Certificate.SharedKeys.v28803, maskMove79), (EN.Certificate.SharedKeys.v28881, maskMove48), (EN.Certificate.SharedKeys.v29522, maskMove69), (EN.Certificate.SharedKeys.v29613, maskMove49), (EN.Certificate.SharedKeys.v29838, maskMove85), (EN.Certificate.SharedKeys.v29884, maskMove54), (EN.Certificate.SharedKeys.v30098, maskMove72), (EN.Certificate.SharedKeys.v30189, maskMove55), (EN.Certificate.SharedKeys.v30108, maskMove81), (EN.Certificate.SharedKeys.v30199, maskMove56), (EN.Certificate.SharedKeys.v30256, maskMove73), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-338077) 16777216, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05768, maskMove25), (EN.Certificate.SharedKeys.v18181, maskMove86), (EN.Certificate.SharedKeys.v18361, maskMove34), (EN.Certificate.SharedKeys.v22302, maskMove62), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v19175, maskMove76), (EN.Certificate.SharedKeys.v19321, maskMove36), (EN.Certificate.SharedKeys.v23046, maskMove63), (EN.Certificate.SharedKeys.v23150, maskMove37), (EN.Certificate.SharedKeys.v25702, maskMove83), (EN.Certificate.SharedKeys.v25731, maskMove38), (EN.Certificate.SharedKeys.v26333, maskMove64), (EN.Certificate.SharedKeys.v26400, maskMove39), (EN.Certificate.SharedKeys.v26353, maskMove77), (EN.Certificate.SharedKeys.v26409, maskMove40), (EN.Certificate.SharedKeys.v27216, maskMove65), (EN.Certificate.SharedKeys.v27267, maskMove41), (EN.Certificate.SharedKeys.v27674, maskMove87), (EN.Certificate.SharedKeys.v27716, maskMove50), (EN.Certificate.SharedKeys.v28812, maskMove70), (EN.Certificate.SharedKeys.v28890, maskMove51), (EN.Certificate.SharedKeys.v28009, maskMove80), (EN.Certificate.SharedKeys.v28060, maskMove52), (EN.Certificate.SharedKeys.v29532, maskMove71), (EN.Certificate.SharedKeys.v29623, maskMove53), (EN.Certificate.SharedKeys.v29838, maskMove85), (EN.Certificate.SharedKeys.v29884, maskMove54), (EN.Certificate.SharedKeys.v30098, maskMove72), (EN.Certificate.SharedKeys.v30189, maskMove55), (EN.Certificate.SharedKeys.v30108, maskMove81), (EN.Certificate.SharedKeys.v30199, maskMove56), (EN.Certificate.SharedKeys.v30256, maskMove73), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-500437) 33554432, #[(⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05767, maskMove25), (EN.Certificate.SharedKeys.v24533, maskMove88), (EN.Certificate.SharedKeys.v24617, maskMove42), (EN.Certificate.SharedKeys.v24962, maskMove66), (EN.Certificate.SharedKeys.v25039, maskMove43), (EN.Certificate.SharedKeys.v24969, maskMove78), (EN.Certificate.SharedKeys.v25045, maskMove44), (EN.Certificate.SharedKeys.v27357, maskMove67), (EN.Certificate.SharedKeys.v27386, maskMove45), (EN.Certificate.SharedKeys.v27650, maskMove84), (EN.Certificate.SharedKeys.v27706, maskMove46), (EN.Certificate.SharedKeys.v27982, maskMove68), (EN.Certificate.SharedKeys.v28049, maskMove47), (EN.Certificate.SharedKeys.v28803, maskMove79), (EN.Certificate.SharedKeys.v28881, maskMove48), (EN.Certificate.SharedKeys.v29522, maskMove69), (EN.Certificate.SharedKeys.v29613, maskMove49), (EN.Certificate.SharedKeys.v27674, maskMove87), (EN.Certificate.SharedKeys.v27716, maskMove50), (EN.Certificate.SharedKeys.v28812, maskMove70), (EN.Certificate.SharedKeys.v28890, maskMove51), (EN.Certificate.SharedKeys.v28009, maskMove80), (EN.Certificate.SharedKeys.v28060, maskMove52), (EN.Certificate.SharedKeys.v29532, maskMove71), (EN.Certificate.SharedKeys.v29623, maskMove53), (EN.Certificate.SharedKeys.v29838, maskMove85), (EN.Certificate.SharedKeys.v29884, maskMove54), (EN.Certificate.SharedKeys.v30098, maskMove72), (EN.Certificate.SharedKeys.v30189, maskMove55), (EN.Certificate.SharedKeys.v30108, maskMove81), (EN.Certificate.SharedKeys.v30199, maskMove56), (EN.Certificate.SharedKeys.v30256, maskMove73), (EN.Certificate.SharedKeys.v30292, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-93131) 8388608, #[(⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03020, maskMove0), (EN.Certificate.SharedKeys.v05779, maskMove25), (EN.Certificate.SharedKeys.v07980, maskMove89), (EN.Certificate.SharedKeys.v08007, maskMove90), (EN.Certificate.SharedKeys.v10871, maskMove91), (EN.Certificate.SharedKeys.v10090, maskMove2), (EN.Certificate.SharedKeys.v11339, maskMove4), (EN.Certificate.SharedKeys.v13273, maskMove6), (EN.Certificate.SharedKeys.v14208, maskMove8), (EN.Certificate.SharedKeys.v10177, maskMove18), (EN.Certificate.SharedKeys.v13305, maskMove20), (EN.Certificate.SharedKeys.v11413, maskMove22), (EN.Certificate.SharedKeys.v14227, maskMove24), (EN.Certificate.SharedKeys.v14621, maskMove10), (EN.Certificate.SharedKeys.v15015, maskMove12), (EN.Certificate.SharedKeys.v15039, maskMove14), (EN.Certificate.SharedKeys.v15401, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-435885) 67108864, #[(⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03019, maskMove0), (EN.Certificate.SharedKeys.v06632, maskMove92), (EN.Certificate.SharedKeys.v07980, maskMove89), (EN.Certificate.SharedKeys.v10274, maskMove93), (EN.Certificate.SharedKeys.v10871, maskMove91), (EN.Certificate.SharedKeys.v10647, maskMove3), (EN.Certificate.SharedKeys.v11339, maskMove4), (EN.Certificate.SharedKeys.v13761, maskMove7), (EN.Certificate.SharedKeys.v14208, maskMove8), (EN.Certificate.SharedKeys.v12723, maskMove94), (EN.Certificate.SharedKeys.v13305, maskMove20), (EN.Certificate.SharedKeys.v13780, maskMove95), (EN.Certificate.SharedKeys.v14227, maskMove24), (EN.Certificate.SharedKeys.v14779, maskMove11), (EN.Certificate.SharedKeys.v15015, maskMove12), (EN.Certificate.SharedKeys.v15239, maskMove15), (EN.Certificate.SharedKeys.v15401, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-214413) 33554432, #[(⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03018, maskMove0), (EN.Certificate.SharedKeys.v06541, maskMove96), (EN.Certificate.SharedKeys.v08007, maskMove90), (EN.Certificate.SharedKeys.v10274, maskMove93), (EN.Certificate.SharedKeys.v10871, maskMove91), (EN.Certificate.SharedKeys.v12618, maskMove97), (EN.Certificate.SharedKeys.v13273, maskMove6), (EN.Certificate.SharedKeys.v13761, maskMove7), (EN.Certificate.SharedKeys.v14208, maskMove8), (EN.Certificate.SharedKeys.v10605, maskMove21), (EN.Certificate.SharedKeys.v11413, maskMove22), (EN.Certificate.SharedKeys.v13780, maskMove95), (EN.Certificate.SharedKeys.v14227, maskMove24), (EN.Certificate.SharedKeys.v14799, maskMove98), (EN.Certificate.SharedKeys.v15039, maskMove14), (EN.Certificate.SharedKeys.v15239, maskMove15), (EN.Certificate.SharedKeys.v15401, maskMove16)]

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
  replayPatternAt 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1362589) 67108864, #[(⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03017, maskMove0), (EN.Certificate.SharedKeys.v08668, maskMove1), (EN.Certificate.SharedKeys.v10090, maskMove2), (EN.Certificate.SharedKeys.v10647, maskMove3), (EN.Certificate.SharedKeys.v11339, maskMove4), (EN.Certificate.SharedKeys.v12618, maskMove97), (EN.Certificate.SharedKeys.v13273, maskMove6), (EN.Certificate.SharedKeys.v13761, maskMove7), (EN.Certificate.SharedKeys.v14208, maskMove8), (EN.Certificate.SharedKeys.v13469, maskMove9), (EN.Certificate.SharedKeys.v14621, maskMove10), (EN.Certificate.SharedKeys.v14779, maskMove11), (EN.Certificate.SharedKeys.v15015, maskMove12), (EN.Certificate.SharedKeys.v14799, maskMove98), (EN.Certificate.SharedKeys.v15039, maskMove14), (EN.Certificate.SharedKeys.v15239, maskMove15), (EN.Certificate.SharedKeys.v15401, maskMove16)]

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
  replayPatternAt 3 ⟨223, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1731857) 67108864, #[(⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03016, maskMove0), (EN.Certificate.SharedKeys.v08885, maskMove17), (EN.Certificate.SharedKeys.v10177, maskMove18), (EN.Certificate.SharedKeys.v12723, maskMove94), (EN.Certificate.SharedKeys.v13305, maskMove20), (EN.Certificate.SharedKeys.v10605, maskMove21), (EN.Certificate.SharedKeys.v11413, maskMove22), (EN.Certificate.SharedKeys.v13780, maskMove95), (EN.Certificate.SharedKeys.v14227, maskMove24), (EN.Certificate.SharedKeys.v13469, maskMove9), (EN.Certificate.SharedKeys.v14621, maskMove10), (EN.Certificate.SharedKeys.v14779, maskMove11), (EN.Certificate.SharedKeys.v15015, maskMove12), (EN.Certificate.SharedKeys.v14799, maskMove98), (EN.Certificate.SharedKeys.v15039, maskMove14), (EN.Certificate.SharedKeys.v15239, maskMove15), (EN.Certificate.SharedKeys.v15401, maskMove16)]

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
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1085871) 67108864, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05779, maskMove25), (EN.Certificate.SharedKeys.v16389, maskMove26), (EN.Certificate.SharedKeys.v17217, maskMove27), (EN.Certificate.SharedKeys.v17222, maskMove28), (EN.Certificate.SharedKeys.v18815, maskMove29), (EN.Certificate.SharedKeys.v18349, maskMove30), (EN.Certificate.SharedKeys.v19307, maskMove31), (EN.Certificate.SharedKeys.v22458, maskMove32), (EN.Certificate.SharedKeys.v23144, maskMove33), (EN.Certificate.SharedKeys.v18364, maskMove34), (EN.Certificate.SharedKeys.v22464, maskMove35), (EN.Certificate.SharedKeys.v19320, maskMove36), (EN.Certificate.SharedKeys.v23148, maskMove37), (EN.Certificate.SharedKeys.v25730, maskMove38), (EN.Certificate.SharedKeys.v26403, maskMove39), (EN.Certificate.SharedKeys.v26408, maskMove40), (EN.Certificate.SharedKeys.v27268, maskMove41), (EN.Certificate.SharedKeys.v24618, maskMove42), (EN.Certificate.SharedKeys.v25041, maskMove43), (EN.Certificate.SharedKeys.v25044, maskMove44), (EN.Certificate.SharedKeys.v27387, maskMove45), (EN.Certificate.SharedKeys.v27709, maskMove46), (EN.Certificate.SharedKeys.v28052, maskMove47), (EN.Certificate.SharedKeys.v28882, maskMove48), (EN.Certificate.SharedKeys.v29614, maskMove49), (EN.Certificate.SharedKeys.v27715, maskMove50), (EN.Certificate.SharedKeys.v28889, maskMove51), (EN.Certificate.SharedKeys.v28059, maskMove52), (EN.Certificate.SharedKeys.v29622, maskMove53), (EN.Certificate.SharedKeys.v29885, maskMove54), (EN.Certificate.SharedKeys.v30190, maskMove55), (EN.Certificate.SharedKeys.v30198, maskMove56), (EN.Certificate.SharedKeys.v30293, maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2357) 8388608, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05778, maskMove25), (EN.Certificate.SharedKeys.v16992, maskMove58), (EN.Certificate.SharedKeys.v17217, maskMove27), (EN.Certificate.SharedKeys.v18695, maskMove59), (EN.Certificate.SharedKeys.v18815, maskMove29), (EN.Certificate.SharedKeys.v19160, maskMove60), (EN.Certificate.SharedKeys.v19307, maskMove31), (EN.Certificate.SharedKeys.v23038, maskMove61), (EN.Certificate.SharedKeys.v23144, maskMove33), (EN.Certificate.SharedKeys.v22301, maskMove62), (EN.Certificate.SharedKeys.v22464, maskMove35), (EN.Certificate.SharedKeys.v23044, maskMove63), (EN.Certificate.SharedKeys.v23148, maskMove37), (EN.Certificate.SharedKeys.v26336, maskMove64), (EN.Certificate.SharedKeys.v26403, maskMove39), (EN.Certificate.SharedKeys.v27217, maskMove65), (EN.Certificate.SharedKeys.v27268, maskMove41), (EN.Certificate.SharedKeys.v24963, maskMove66), (EN.Certificate.SharedKeys.v25041, maskMove43), (EN.Certificate.SharedKeys.v27359, maskMove67), (EN.Certificate.SharedKeys.v27387, maskMove45), (EN.Certificate.SharedKeys.v27985, maskMove68), (EN.Certificate.SharedKeys.v28052, maskMove47), (EN.Certificate.SharedKeys.v29523, maskMove69), (EN.Certificate.SharedKeys.v29614, maskMove49), (EN.Certificate.SharedKeys.v28811, maskMove70), (EN.Certificate.SharedKeys.v28889, maskMove51), (EN.Certificate.SharedKeys.v29531, maskMove71), (EN.Certificate.SharedKeys.v29622, maskMove53), (EN.Certificate.SharedKeys.v30099, maskMove72), (EN.Certificate.SharedKeys.v30190, maskMove55), (EN.Certificate.SharedKeys.v30257, maskMove73), (EN.Certificate.SharedKeys.v30293, maskMove57)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (54741) 2097152, #[(⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05777, maskMove25), (EN.Certificate.SharedKeys.v16996, maskMove74), (EN.Certificate.SharedKeys.v17222, maskMove28), (EN.Certificate.SharedKeys.v18695, maskMove59), (EN.Certificate.SharedKeys.v18815, maskMove29), (EN.Certificate.SharedKeys.v22295, maskMove75), (EN.Certificate.SharedKeys.v22458, maskMove32), (EN.Certificate.SharedKeys.v23038, maskMove61), (EN.Certificate.SharedKeys.v23144, maskMove33), (EN.Certificate.SharedKeys.v19174, maskMove76), (EN.Certificate.SharedKeys.v19320, maskMove36), (EN.Certificate.SharedKeys.v23044, maskMove63), (EN.Certificate.SharedKeys.v23148, maskMove37), (EN.Certificate.SharedKeys.v26350, maskMove77), (EN.Certificate.SharedKeys.v26408, maskMove40), (EN.Certificate.SharedKeys.v27217, maskMove65), (EN.Certificate.SharedKeys.v27268, maskMove41), (EN.Certificate.SharedKeys.v24968, maskMove78), (EN.Certificate.SharedKeys.v25044, maskMove44), (EN.Certificate.SharedKeys.v27359, maskMove67), (EN.Certificate.SharedKeys.v27387, maskMove45), (EN.Certificate.SharedKeys.v28804, maskMove79), (EN.Certificate.SharedKeys.v28882, maskMove48), (EN.Certificate.SharedKeys.v29523, maskMove69), (EN.Certificate.SharedKeys.v29614, maskMove49), (EN.Certificate.SharedKeys.v28006, maskMove80), (EN.Certificate.SharedKeys.v28059, maskMove52), (EN.Certificate.SharedKeys.v29531, maskMove71), (EN.Certificate.SharedKeys.v29622, maskMove53), (EN.Certificate.SharedKeys.v30107, maskMove81), (EN.Certificate.SharedKeys.v30198, maskMove56), (EN.Certificate.SharedKeys.v30257, maskMove73), (EN.Certificate.SharedKeys.v30293, maskMove57)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06192
end
