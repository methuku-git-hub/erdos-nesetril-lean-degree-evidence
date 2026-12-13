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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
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
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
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
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-410561) 67108864, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05218, maskMove0), (EN.Certificate.SharedKeys.v16437, maskMove1), (EN.Certificate.SharedKeys.v16969, maskMove2), (EN.Certificate.SharedKeys.v18406, maskMove3), (EN.Certificate.SharedKeys.v18557, maskMove4), (EN.Certificate.SharedKeys.v18467, maskMove5), (EN.Certificate.SharedKeys.v18886, maskMove6), (EN.Certificate.SharedKeys.v22547, maskMove7), (EN.Certificate.SharedKeys.v22612, maskMove8), (EN.Certificate.SharedKeys.v22116, maskMove9), (EN.Certificate.SharedKeys.v22281, maskMove10), (EN.Certificate.SharedKeys.v22764, maskMove11), (EN.Certificate.SharedKeys.v22851, maskMove12), (EN.Certificate.SharedKeys.v25865, maskMove13), (EN.Certificate.SharedKeys.v25920, maskMove14), (EN.Certificate.SharedKeys.v26839, maskMove15), (EN.Certificate.SharedKeys.v26917, maskMove16), (EN.Certificate.SharedKeys.v22226, maskMove17), (EN.Certificate.SharedKeys.v24237, maskMove18), (EN.Certificate.SharedKeys.v25783, maskMove19), (EN.Certificate.SharedKeys.v26459, maskMove20), (EN.Certificate.SharedKeys.v26106, maskMove21), (EN.Certificate.SharedKeys.v26652, maskMove22), (EN.Certificate.SharedKeys.v28919, maskMove23), (EN.Certificate.SharedKeys.v28965, maskMove24), (EN.Certificate.SharedKeys.v28322, maskMove25), (EN.Certificate.SharedKeys.v28388, maskMove26), (EN.Certificate.SharedKeys.v29014, maskMove27), (EN.Certificate.SharedKeys.v29057, maskMove28), (EN.Certificate.SharedKeys.v29241, maskMove29), (EN.Certificate.SharedKeys.v29319, maskMove30), (EN.Certificate.SharedKeys.v29541, maskMove31), (EN.Certificate.SharedKeys.v29632, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (589231) 67108864, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05217, maskMove0), (EN.Certificate.SharedKeys.v16880, maskMove33), (EN.Certificate.SharedKeys.v17087, maskMove34), (EN.Certificate.SharedKeys.v18406, maskMove3), (EN.Certificate.SharedKeys.v18557, maskMove4), (EN.Certificate.SharedKeys.v21858, maskMove35), (EN.Certificate.SharedKeys.v21989, maskMove36), (EN.Certificate.SharedKeys.v22547, maskMove7), (EN.Certificate.SharedKeys.v22612, maskMove8), (EN.Certificate.SharedKeys.v19062, maskMove37), (EN.Certificate.SharedKeys.v19232, maskMove38), (EN.Certificate.SharedKeys.v22764, maskMove11), (EN.Certificate.SharedKeys.v22851, maskMove12), (EN.Certificate.SharedKeys.v26171, maskMove39), (EN.Certificate.SharedKeys.v26237, maskMove40), (EN.Certificate.SharedKeys.v26839, maskMove15), (EN.Certificate.SharedKeys.v26917, maskMove16), (EN.Certificate.SharedKeys.v24654, maskMove41), (EN.Certificate.SharedKeys.v24811, maskMove42), (EN.Certificate.SharedKeys.v25783, maskMove19), (EN.Certificate.SharedKeys.v26459, maskMove20), (EN.Certificate.SharedKeys.v28135, maskMove43), (EN.Certificate.SharedKeys.v28201, maskMove44), (EN.Certificate.SharedKeys.v28919, maskMove23), (EN.Certificate.SharedKeys.v28965, maskMove24), (EN.Certificate.SharedKeys.v27823, maskMove45), (EN.Certificate.SharedKeys.v27889, maskMove46), (EN.Certificate.SharedKeys.v29014, maskMove27), (EN.Certificate.SharedKeys.v29057, maskMove28), (EN.Certificate.SharedKeys.v29385, maskMove47), (EN.Certificate.SharedKeys.v29463, maskMove48), (EN.Certificate.SharedKeys.v29541, maskMove31), (EN.Certificate.SharedKeys.v29632, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-193229) 67108864, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05216, maskMove0), (EN.Certificate.SharedKeys.v17942, maskMove49), (EN.Certificate.SharedKeys.v18155, maskMove50), (EN.Certificate.SharedKeys.v18467, maskMove5), (EN.Certificate.SharedKeys.v18886, maskMove6), (EN.Certificate.SharedKeys.v21858, maskMove35), (EN.Certificate.SharedKeys.v21989, maskMove36), (EN.Certificate.SharedKeys.v22547, maskMove7), (EN.Certificate.SharedKeys.v22612, maskMove8), (EN.Certificate.SharedKeys.v25668, maskMove51), (EN.Certificate.SharedKeys.v25695, maskMove52), (EN.Certificate.SharedKeys.v25865, maskMove13), (EN.Certificate.SharedKeys.v25920, maskMove14), (EN.Certificate.SharedKeys.v26171, maskMove39), (EN.Certificate.SharedKeys.v26237, maskMove40), (EN.Certificate.SharedKeys.v26839, maskMove15), (EN.Certificate.SharedKeys.v26917, maskMove16), (EN.Certificate.SharedKeys.v25982, maskMove53), (EN.Certificate.SharedKeys.v26542, maskMove54), (EN.Certificate.SharedKeys.v26106, maskMove21), (EN.Certificate.SharedKeys.v26652, maskMove22), (EN.Certificate.SharedKeys.v28135, maskMove43), (EN.Certificate.SharedKeys.v28201, maskMove44), (EN.Certificate.SharedKeys.v28919, maskMove23), (EN.Certificate.SharedKeys.v28965, maskMove24), (EN.Certificate.SharedKeys.v29109, maskMove55), (EN.Certificate.SharedKeys.v29175, maskMove56), (EN.Certificate.SharedKeys.v29241, maskMove29), (EN.Certificate.SharedKeys.v29319, maskMove30), (EN.Certificate.SharedKeys.v29385, maskMove47), (EN.Certificate.SharedKeys.v29463, maskMove48), (EN.Certificate.SharedKeys.v29541, maskMove31), (EN.Certificate.SharedKeys.v29632, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (937525) 67108864, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05215, maskMove0), (EN.Certificate.SharedKeys.v18127, maskMove57), (EN.Certificate.SharedKeys.v18307, maskMove58), (EN.Certificate.SharedKeys.v22116, maskMove9), (EN.Certificate.SharedKeys.v22281, maskMove10), (EN.Certificate.SharedKeys.v19062, maskMove37), (EN.Certificate.SharedKeys.v19232, maskMove38), (EN.Certificate.SharedKeys.v22764, maskMove11), (EN.Certificate.SharedKeys.v22851, maskMove12), (EN.Certificate.SharedKeys.v25668, maskMove51), (EN.Certificate.SharedKeys.v25695, maskMove52), (EN.Certificate.SharedKeys.v25865, maskMove13), (EN.Certificate.SharedKeys.v25920, maskMove14), (EN.Certificate.SharedKeys.v26171, maskMove39), (EN.Certificate.SharedKeys.v26237, maskMove40), (EN.Certificate.SharedKeys.v26839, maskMove15), (EN.Certificate.SharedKeys.v26917, maskMove16), (EN.Certificate.SharedKeys.v27519, maskMove59), (EN.Certificate.SharedKeys.v27574, maskMove60), (EN.Certificate.SharedKeys.v28322, maskMove25), (EN.Certificate.SharedKeys.v28388, maskMove26), (EN.Certificate.SharedKeys.v27823, maskMove45), (EN.Certificate.SharedKeys.v27889, maskMove46), (EN.Certificate.SharedKeys.v29014, maskMove27), (EN.Certificate.SharedKeys.v29057, maskMove28), (EN.Certificate.SharedKeys.v29109, maskMove55), (EN.Certificate.SharedKeys.v29175, maskMove56), (EN.Certificate.SharedKeys.v29241, maskMove29), (EN.Certificate.SharedKeys.v29319, maskMove30), (EN.Certificate.SharedKeys.v29385, maskMove47), (EN.Certificate.SharedKeys.v29463, maskMove48), (EN.Certificate.SharedKeys.v29541, maskMove31), (EN.Certificate.SharedKeys.v29632, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-531237) 67108864, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05214, maskMove0), (EN.Certificate.SharedKeys.v21822, maskMove61), (EN.Certificate.SharedKeys.v24175, maskMove62), (EN.Certificate.SharedKeys.v22226, maskMove17), (EN.Certificate.SharedKeys.v24237, maskMove18), (EN.Certificate.SharedKeys.v24654, maskMove41), (EN.Certificate.SharedKeys.v24811, maskMove42), (EN.Certificate.SharedKeys.v25783, maskMove19), (EN.Certificate.SharedKeys.v26459, maskMove20), (EN.Certificate.SharedKeys.v25982, maskMove53), (EN.Certificate.SharedKeys.v26542, maskMove54), (EN.Certificate.SharedKeys.v26106, maskMove21), (EN.Certificate.SharedKeys.v26652, maskMove22), (EN.Certificate.SharedKeys.v28135, maskMove43), (EN.Certificate.SharedKeys.v28201, maskMove44), (EN.Certificate.SharedKeys.v28919, maskMove23), (EN.Certificate.SharedKeys.v28965, maskMove24), (EN.Certificate.SharedKeys.v27519, maskMove59), (EN.Certificate.SharedKeys.v27574, maskMove60), (EN.Certificate.SharedKeys.v28322, maskMove25), (EN.Certificate.SharedKeys.v28388, maskMove26), (EN.Certificate.SharedKeys.v27823, maskMove45), (EN.Certificate.SharedKeys.v27889, maskMove46), (EN.Certificate.SharedKeys.v29014, maskMove27), (EN.Certificate.SharedKeys.v29057, maskMove28), (EN.Certificate.SharedKeys.v29109, maskMove55), (EN.Certificate.SharedKeys.v29175, maskMove56), (EN.Certificate.SharedKeys.v29241, maskMove29), (EN.Certificate.SharedKeys.v29319, maskMove30), (EN.Certificate.SharedKeys.v29385, maskMove47), (EN.Certificate.SharedKeys.v29463, maskMove48), (EN.Certificate.SharedKeys.v29541, maskMove31), (EN.Certificate.SharedKeys.v29632, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-444409) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00572, maskMove63), (EN.Certificate.SharedKeys.v01480, maskMove64), (EN.Certificate.SharedKeys.v01772, maskMove65), (EN.Certificate.SharedKeys.v02817, maskMove66), (EN.Certificate.SharedKeys.v03304, maskMove67), (EN.Certificate.SharedKeys.v02856, maskMove68), (EN.Certificate.SharedKeys.v03319, maskMove69), (EN.Certificate.SharedKeys.v03559, maskMove70), (EN.Certificate.SharedKeys.v03682, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-609255) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00565, maskMove63), (EN.Certificate.SharedKeys.v02105, maskMove72), (EN.Certificate.SharedKeys.v02817, maskMove66), (EN.Certificate.SharedKeys.v02874, maskMove73), (EN.Certificate.SharedKeys.v03304, maskMove67), (EN.Certificate.SharedKeys.v03215, maskMove74), (EN.Certificate.SharedKeys.v03559, maskMove70), (EN.Certificate.SharedKeys.v03573, maskMove75), (EN.Certificate.SharedKeys.v03682, maskMove71)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-552877) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00568, maskMove63), (EN.Certificate.SharedKeys.v01512, maskMove76), (EN.Certificate.SharedKeys.v01772, maskMove65), (EN.Certificate.SharedKeys.v02874, maskMove73), (EN.Certificate.SharedKeys.v03304, maskMove67), (EN.Certificate.SharedKeys.v02893, maskMove77), (EN.Certificate.SharedKeys.v03319, maskMove69), (EN.Certificate.SharedKeys.v03573, maskMove75), (EN.Certificate.SharedKeys.v03682, maskMove71)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1351573) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00564, maskMove63), (EN.Certificate.SharedKeys.v02230, maskMove78), (EN.Certificate.SharedKeys.v02856, maskMove68), (EN.Certificate.SharedKeys.v02893, maskMove77), (EN.Certificate.SharedKeys.v03319, maskMove69), (EN.Certificate.SharedKeys.v03215, maskMove74), (EN.Certificate.SharedKeys.v03559, maskMove70), (EN.Certificate.SharedKeys.v03573, maskMove75), (EN.Certificate.SharedKeys.v03682, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (296113) 33554432, #[(⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02100, maskMove79), (EN.Certificate.SharedKeys.v05226, maskMove80), (EN.Certificate.SharedKeys.v06436, maskMove81), (EN.Certificate.SharedKeys.v07484, maskMove82), (EN.Certificate.SharedKeys.v08940, maskMove83), (EN.Certificate.SharedKeys.v08689, maskMove84), (EN.Certificate.SharedKeys.v09208, maskMove85), (EN.Certificate.SharedKeys.v12040, maskMove86), (EN.Certificate.SharedKeys.v12160, maskMove87), (EN.Certificate.SharedKeys.v09812, maskMove88), (EN.Certificate.SharedKeys.v12599, maskMove89), (EN.Certificate.SharedKeys.v10982, maskMove90), (EN.Certificate.SharedKeys.v13400, maskMove91), (EN.Certificate.SharedKeys.v13509, maskMove92), (EN.Certificate.SharedKeys.v13712, maskMove93), (EN.Certificate.SharedKeys.v13989, maskMove94), (EN.Certificate.SharedKeys.v14265, maskMove95)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-457281) 67108864, #[(⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02105, maskMove79), (EN.Certificate.SharedKeys.v04582, maskMove96), (EN.Certificate.SharedKeys.v06436, maskMove81), (EN.Certificate.SharedKeys.v06484, maskMove97), (EN.Certificate.SharedKeys.v08940, maskMove83), (EN.Certificate.SharedKeys.v06707, maskMove98), (EN.Certificate.SharedKeys.v09208, maskMove85), (EN.Certificate.SharedKeys.v09247, maskMove99), (EN.Certificate.SharedKeys.v12160, maskMove87), (EN.Certificate.SharedKeys.v12393, maskMove100), (EN.Certificate.SharedKeys.v12599, maskMove89), (EN.Certificate.SharedKeys.v12619, maskMove101), (EN.Certificate.SharedKeys.v13400, maskMove91), (EN.Certificate.SharedKeys.v12925, maskMove102), (EN.Certificate.SharedKeys.v13712, maskMove93), (EN.Certificate.SharedKeys.v13757, maskMove103), (EN.Certificate.SharedKeys.v14265, maskMove95)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (997) 16777216, #[(⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02099, maskMove79), (EN.Certificate.SharedKeys.v05287, maskMove104), (EN.Certificate.SharedKeys.v06484, maskMove97), (EN.Certificate.SharedKeys.v07484, maskMove82), (EN.Certificate.SharedKeys.v08940, maskMove83), (EN.Certificate.SharedKeys.v08736, maskMove105), (EN.Certificate.SharedKeys.v09247, maskMove99), (EN.Certificate.SharedKeys.v12040, maskMove86), (EN.Certificate.SharedKeys.v12160, maskMove87), (EN.Certificate.SharedKeys.v09832, maskMove106), (EN.Certificate.SharedKeys.v12619, maskMove101), (EN.Certificate.SharedKeys.v10982, maskMove90), (EN.Certificate.SharedKeys.v13400, maskMove91), (EN.Certificate.SharedKeys.v13554, maskMove107), (EN.Certificate.SharedKeys.v13757, maskMove103), (EN.Certificate.SharedKeys.v13989, maskMove94), (EN.Certificate.SharedKeys.v14265, maskMove95)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-217363) 16777216, #[(⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02098, maskMove79), (EN.Certificate.SharedKeys.v05861, maskMove108), (EN.Certificate.SharedKeys.v06707, maskMove98), (EN.Certificate.SharedKeys.v08689, maskMove84), (EN.Certificate.SharedKeys.v09208, maskMove85), (EN.Certificate.SharedKeys.v08736, maskMove105), (EN.Certificate.SharedKeys.v09247, maskMove99), (EN.Certificate.SharedKeys.v12040, maskMove86), (EN.Certificate.SharedKeys.v12160, maskMove87), (EN.Certificate.SharedKeys.v12792, maskMove109), (EN.Certificate.SharedKeys.v12925, maskMove102), (EN.Certificate.SharedKeys.v13509, maskMove92), (EN.Certificate.SharedKeys.v13712, maskMove93), (EN.Certificate.SharedKeys.v13554, maskMove107), (EN.Certificate.SharedKeys.v13757, maskMove103), (EN.Certificate.SharedKeys.v13989, maskMove94), (EN.Certificate.SharedKeys.v14265, maskMove95)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (145551) 67108864, #[(⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02097, maskMove79), (EN.Certificate.SharedKeys.v08607, maskMove110), (EN.Certificate.SharedKeys.v12393, maskMove100), (EN.Certificate.SharedKeys.v09812, maskMove88), (EN.Certificate.SharedKeys.v12599, maskMove89), (EN.Certificate.SharedKeys.v09832, maskMove106), (EN.Certificate.SharedKeys.v12619, maskMove101), (EN.Certificate.SharedKeys.v10982, maskMove90), (EN.Certificate.SharedKeys.v13400, maskMove91), (EN.Certificate.SharedKeys.v12792, maskMove109), (EN.Certificate.SharedKeys.v12925, maskMove102), (EN.Certificate.SharedKeys.v13509, maskMove92), (EN.Certificate.SharedKeys.v13712, maskMove93), (EN.Certificate.SharedKeys.v13554, maskMove107), (EN.Certificate.SharedKeys.v13757, maskMove103), (EN.Certificate.SharedKeys.v13989, maskMove94), (EN.Certificate.SharedKeys.v14265, maskMove95)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-143653) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01480, maskMove64), (EN.Certificate.SharedKeys.v04135, maskMove111), (EN.Certificate.SharedKeys.v04380, maskMove112), (EN.Certificate.SharedKeys.v05696, maskMove113), (EN.Certificate.SharedKeys.v06821, maskMove114), (EN.Certificate.SharedKeys.v05707, maskMove115), (EN.Certificate.SharedKeys.v06826, maskMove116), (EN.Certificate.SharedKeys.v08492, maskMove117), (EN.Certificate.SharedKeys.v09372, maskMove118), (EN.Certificate.SharedKeys.v07310, maskMove119), (EN.Certificate.SharedKeys.v07887, maskMove120), (EN.Certificate.SharedKeys.v10066, maskMove121), (EN.Certificate.SharedKeys.v10741, maskMove122), (EN.Certificate.SharedKeys.v10078, maskMove123), (EN.Certificate.SharedKeys.v10753, maskMove124), (EN.Certificate.SharedKeys.v11310, maskMove125), (EN.Certificate.SharedKeys.v11645, maskMove126)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-228805) 33554432, #[(⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01471, maskMove64), (EN.Certificate.SharedKeys.v05225, maskMove127), (EN.Certificate.SharedKeys.v05696, maskMove113), (EN.Certificate.SharedKeys.v06414, maskMove128), (EN.Certificate.SharedKeys.v06821, maskMove114), (EN.Certificate.SharedKeys.v08355, maskMove129), (EN.Certificate.SharedKeys.v08492, maskMove117), (EN.Certificate.SharedKeys.v09187, maskMove130), (EN.Certificate.SharedKeys.v09372, maskMove118), (EN.Certificate.SharedKeys.v09809, maskMove131), (EN.Certificate.SharedKeys.v10066, maskMove121), (EN.Certificate.SharedKeys.v10421, maskMove132), (EN.Certificate.SharedKeys.v10741, maskMove122), (EN.Certificate.SharedKeys.v11085, maskMove133), (EN.Certificate.SharedKeys.v11310, maskMove125), (EN.Certificate.SharedKeys.v11490, maskMove134), (EN.Certificate.SharedKeys.v11645, maskMove126)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-842837) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01475, maskMove0), (EN.Certificate.SharedKeys.v04263, maskMove1), (EN.Certificate.SharedKeys.v04380, maskMove2), (EN.Certificate.SharedKeys.v06414, maskMove3), (EN.Certificate.SharedKeys.v06821, maskMove4), (EN.Certificate.SharedKeys.v06419, maskMove5), (EN.Certificate.SharedKeys.v06826, maskMove6), (EN.Certificate.SharedKeys.v09187, maskMove7), (EN.Certificate.SharedKeys.v09372, maskMove8), (EN.Certificate.SharedKeys.v07639, maskMove9), (EN.Certificate.SharedKeys.v07887, maskMove10), (EN.Certificate.SharedKeys.v10421, maskMove11), (EN.Certificate.SharedKeys.v10741, maskMove12), (EN.Certificate.SharedKeys.v10433, maskMove13), (EN.Certificate.SharedKeys.v10753, maskMove14), (EN.Certificate.SharedKeys.v11490, maskMove15), (EN.Certificate.SharedKeys.v11645, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-516907) 33554432, #[(⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01470, maskMove0), (EN.Certificate.SharedKeys.v05272, maskMove17), (EN.Certificate.SharedKeys.v05707, maskMove18), (EN.Certificate.SharedKeys.v06419, maskMove5), (EN.Certificate.SharedKeys.v06826, maskMove6), (EN.Certificate.SharedKeys.v08355, maskMove19), (EN.Certificate.SharedKeys.v08492, maskMove20), (EN.Certificate.SharedKeys.v09187, maskMove7), (EN.Certificate.SharedKeys.v09372, maskMove8), (EN.Certificate.SharedKeys.v09821, maskMove21), (EN.Certificate.SharedKeys.v10078, maskMove22), (EN.Certificate.SharedKeys.v10433, maskMove13), (EN.Certificate.SharedKeys.v10753, maskMove14), (EN.Certificate.SharedKeys.v11085, maskMove23), (EN.Certificate.SharedKeys.v11310, maskMove24), (EN.Certificate.SharedKeys.v11490, maskMove15), (EN.Certificate.SharedKeys.v11645, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1071309) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01469, maskMove0), (EN.Certificate.SharedKeys.v07111, maskMove25), (EN.Certificate.SharedKeys.v07310, maskMove26), (EN.Certificate.SharedKeys.v07639, maskMove9), (EN.Certificate.SharedKeys.v07887, maskMove10), (EN.Certificate.SharedKeys.v09809, maskMove27), (EN.Certificate.SharedKeys.v10066, maskMove28), (EN.Certificate.SharedKeys.v10421, maskMove11), (EN.Certificate.SharedKeys.v10741, maskMove12), (EN.Certificate.SharedKeys.v09821, maskMove21), (EN.Certificate.SharedKeys.v10078, maskMove22), (EN.Certificate.SharedKeys.v10433, maskMove13), (EN.Certificate.SharedKeys.v10753, maskMove14), (EN.Certificate.SharedKeys.v11085, maskMove23), (EN.Certificate.SharedKeys.v11310, maskMove24), (EN.Certificate.SharedKeys.v11490, maskMove15), (EN.Certificate.SharedKeys.v11645, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-962099) 67108864, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05226, maskMove29), (EN.Certificate.SharedKeys.v16305, maskMove30), (EN.Certificate.SharedKeys.v16970, maskMove31), (EN.Certificate.SharedKeys.v17081, maskMove32), (EN.Certificate.SharedKeys.v18558, maskMove33), (EN.Certificate.SharedKeys.v18157, maskMove34), (EN.Certificate.SharedKeys.v18888, maskMove35), (EN.Certificate.SharedKeys.v21990, maskMove36), (EN.Certificate.SharedKeys.v22613, maskMove37), (EN.Certificate.SharedKeys.v18299, maskMove38), (EN.Certificate.SharedKeys.v22272, maskMove39), (EN.Certificate.SharedKeys.v19226, maskMove40), (EN.Certificate.SharedKeys.v22844, maskMove41), (EN.Certificate.SharedKeys.v25698, maskMove42), (EN.Certificate.SharedKeys.v25923, maskMove43), (EN.Certificate.SharedKeys.v26228, maskMove44), (EN.Certificate.SharedKeys.v26918, maskMove45), (EN.Certificate.SharedKeys.v24178, maskMove46), (EN.Certificate.SharedKeys.v24240, maskMove47), (EN.Certificate.SharedKeys.v24802, maskMove48), (EN.Certificate.SharedKeys.v26462, maskMove49), (EN.Certificate.SharedKeys.v26547, maskMove50), (EN.Certificate.SharedKeys.v26658, maskMove51), (EN.Certificate.SharedKeys.v28202, maskMove52), (EN.Certificate.SharedKeys.v28966, maskMove53), (EN.Certificate.SharedKeys.v27566, maskMove54), (EN.Certificate.SharedKeys.v28379, maskMove55), (EN.Certificate.SharedKeys.v27880, maskMove56), (EN.Certificate.SharedKeys.v29047, maskMove57), (EN.Certificate.SharedKeys.v29176, maskMove58), (EN.Certificate.SharedKeys.v29320, maskMove59), (EN.Certificate.SharedKeys.v29464, maskMove60), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-46555) 16777216, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05225, maskMove29), (EN.Certificate.SharedKeys.v16440, maskMove62), (EN.Certificate.SharedKeys.v16970, maskMove31), (EN.Certificate.SharedKeys.v18407, maskMove63), (EN.Certificate.SharedKeys.v18558, maskMove33), (EN.Certificate.SharedKeys.v18472, maskMove64), (EN.Certificate.SharedKeys.v18888, maskMove35), (EN.Certificate.SharedKeys.v22548, maskMove65), (EN.Certificate.SharedKeys.v22613, maskMove37), (EN.Certificate.SharedKeys.v22109, maskMove66), (EN.Certificate.SharedKeys.v22272, maskMove39), (EN.Certificate.SharedKeys.v22755, maskMove67), (EN.Certificate.SharedKeys.v22844, maskMove41), (EN.Certificate.SharedKeys.v25867, maskMove68), (EN.Certificate.SharedKeys.v25923, maskMove43), (EN.Certificate.SharedKeys.v26840, maskMove69), (EN.Certificate.SharedKeys.v26918, maskMove45), (EN.Certificate.SharedKeys.v22232, maskMove70), (EN.Certificate.SharedKeys.v24240, maskMove47), (EN.Certificate.SharedKeys.v25787, maskMove71), (EN.Certificate.SharedKeys.v26462, maskMove49), (EN.Certificate.SharedKeys.v26112, maskMove72), (EN.Certificate.SharedKeys.v26658, maskMove51), (EN.Certificate.SharedKeys.v28920, maskMove73), (EN.Certificate.SharedKeys.v28966, maskMove53), (EN.Certificate.SharedKeys.v28313, maskMove74), (EN.Certificate.SharedKeys.v28379, maskMove55), (EN.Certificate.SharedKeys.v29004, maskMove75), (EN.Certificate.SharedKeys.v29047, maskMove57), (EN.Certificate.SharedKeys.v29242, maskMove76), (EN.Certificate.SharedKeys.v29320, maskMove59), (EN.Certificate.SharedKeys.v29542, maskMove77), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (525289) 33554432, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05224, maskMove29), (EN.Certificate.SharedKeys.v16876, maskMove78), (EN.Certificate.SharedKeys.v17081, maskMove32), (EN.Certificate.SharedKeys.v18407, maskMove63), (EN.Certificate.SharedKeys.v18558, maskMove33), (EN.Certificate.SharedKeys.v21859, maskMove79), (EN.Certificate.SharedKeys.v21990, maskMove36), (EN.Certificate.SharedKeys.v22548, maskMove65), (EN.Certificate.SharedKeys.v22613, maskMove37), (EN.Certificate.SharedKeys.v19054, maskMove80), (EN.Certificate.SharedKeys.v19226, maskMove40), (EN.Certificate.SharedKeys.v22755, maskMove67), (EN.Certificate.SharedKeys.v22844, maskMove41), (EN.Certificate.SharedKeys.v26162, maskMove81), (EN.Certificate.SharedKeys.v26228, maskMove44), (EN.Certificate.SharedKeys.v26840, maskMove69), (EN.Certificate.SharedKeys.v26918, maskMove45), (EN.Certificate.SharedKeys.v24649, maskMove82), (EN.Certificate.SharedKeys.v24802, maskMove48), (EN.Certificate.SharedKeys.v25787, maskMove71), (EN.Certificate.SharedKeys.v26462, maskMove49), (EN.Certificate.SharedKeys.v28136, maskMove83), (EN.Certificate.SharedKeys.v28202, maskMove52), (EN.Certificate.SharedKeys.v28920, maskMove73), (EN.Certificate.SharedKeys.v28966, maskMove53), (EN.Certificate.SharedKeys.v27814, maskMove84), (EN.Certificate.SharedKeys.v27880, maskMove56), (EN.Certificate.SharedKeys.v29004, maskMove75), (EN.Certificate.SharedKeys.v29047, maskMove57), (EN.Certificate.SharedKeys.v29386, maskMove85), (EN.Certificate.SharedKeys.v29464, maskMove60), (EN.Certificate.SharedKeys.v29542, maskMove77), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2101) 1048576, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05223, maskMove29), (EN.Certificate.SharedKeys.v17944, maskMove86), (EN.Certificate.SharedKeys.v18157, maskMove34), (EN.Certificate.SharedKeys.v18472, maskMove64), (EN.Certificate.SharedKeys.v18888, maskMove35), (EN.Certificate.SharedKeys.v21859, maskMove79), (EN.Certificate.SharedKeys.v21990, maskMove36), (EN.Certificate.SharedKeys.v22548, maskMove65), (EN.Certificate.SharedKeys.v22613, maskMove37), (EN.Certificate.SharedKeys.v25670, maskMove87), (EN.Certificate.SharedKeys.v25698, maskMove42), (EN.Certificate.SharedKeys.v25867, maskMove68), (EN.Certificate.SharedKeys.v25923, maskMove43), (EN.Certificate.SharedKeys.v26162, maskMove81), (EN.Certificate.SharedKeys.v26228, maskMove44), (EN.Certificate.SharedKeys.v26840, maskMove69), (EN.Certificate.SharedKeys.v26918, maskMove45), (EN.Certificate.SharedKeys.v25987, maskMove88), (EN.Certificate.SharedKeys.v26547, maskMove50), (EN.Certificate.SharedKeys.v26112, maskMove72), (EN.Certificate.SharedKeys.v26658, maskMove51), (EN.Certificate.SharedKeys.v28136, maskMove83), (EN.Certificate.SharedKeys.v28202, maskMove52), (EN.Certificate.SharedKeys.v28920, maskMove73), (EN.Certificate.SharedKeys.v28966, maskMove53), (EN.Certificate.SharedKeys.v29110, maskMove89), (EN.Certificate.SharedKeys.v29176, maskMove58), (EN.Certificate.SharedKeys.v29242, maskMove76), (EN.Certificate.SharedKeys.v29320, maskMove59), (EN.Certificate.SharedKeys.v29386, maskMove85), (EN.Certificate.SharedKeys.v29464, maskMove60), (EN.Certificate.SharedKeys.v29542, maskMove77), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-395257) 67108864, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05222, maskMove29), (EN.Certificate.SharedKeys.v18120, maskMove90), (EN.Certificate.SharedKeys.v18299, maskMove38), (EN.Certificate.SharedKeys.v22109, maskMove66), (EN.Certificate.SharedKeys.v22272, maskMove39), (EN.Certificate.SharedKeys.v19054, maskMove80), (EN.Certificate.SharedKeys.v19226, maskMove40), (EN.Certificate.SharedKeys.v22755, maskMove67), (EN.Certificate.SharedKeys.v22844, maskMove41), (EN.Certificate.SharedKeys.v25670, maskMove87), (EN.Certificate.SharedKeys.v25698, maskMove42), (EN.Certificate.SharedKeys.v25867, maskMove68), (EN.Certificate.SharedKeys.v25923, maskMove43), (EN.Certificate.SharedKeys.v26162, maskMove81), (EN.Certificate.SharedKeys.v26228, maskMove44), (EN.Certificate.SharedKeys.v26840, maskMove69), (EN.Certificate.SharedKeys.v26918, maskMove45), (EN.Certificate.SharedKeys.v27511, maskMove91), (EN.Certificate.SharedKeys.v27566, maskMove54), (EN.Certificate.SharedKeys.v28313, maskMove74), (EN.Certificate.SharedKeys.v28379, maskMove55), (EN.Certificate.SharedKeys.v27814, maskMove84), (EN.Certificate.SharedKeys.v27880, maskMove56), (EN.Certificate.SharedKeys.v29004, maskMove75), (EN.Certificate.SharedKeys.v29047, maskMove57), (EN.Certificate.SharedKeys.v29110, maskMove89), (EN.Certificate.SharedKeys.v29176, maskMove58), (EN.Certificate.SharedKeys.v29242, maskMove76), (EN.Certificate.SharedKeys.v29320, maskMove59), (EN.Certificate.SharedKeys.v29386, maskMove85), (EN.Certificate.SharedKeys.v29464, maskMove60), (EN.Certificate.SharedKeys.v29542, maskMove77), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-79411) 67108864, #[(⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05221, maskMove29), (EN.Certificate.SharedKeys.v21827, maskMove92), (EN.Certificate.SharedKeys.v24178, maskMove46), (EN.Certificate.SharedKeys.v22232, maskMove70), (EN.Certificate.SharedKeys.v24240, maskMove47), (EN.Certificate.SharedKeys.v24649, maskMove82), (EN.Certificate.SharedKeys.v24802, maskMove48), (EN.Certificate.SharedKeys.v25787, maskMove71), (EN.Certificate.SharedKeys.v26462, maskMove49), (EN.Certificate.SharedKeys.v25987, maskMove88), (EN.Certificate.SharedKeys.v26547, maskMove50), (EN.Certificate.SharedKeys.v26112, maskMove72), (EN.Certificate.SharedKeys.v26658, maskMove51), (EN.Certificate.SharedKeys.v28136, maskMove83), (EN.Certificate.SharedKeys.v28202, maskMove52), (EN.Certificate.SharedKeys.v28920, maskMove73), (EN.Certificate.SharedKeys.v28966, maskMove53), (EN.Certificate.SharedKeys.v27511, maskMove91), (EN.Certificate.SharedKeys.v27566, maskMove54), (EN.Certificate.SharedKeys.v28313, maskMove74), (EN.Certificate.SharedKeys.v28379, maskMove55), (EN.Certificate.SharedKeys.v27814, maskMove84), (EN.Certificate.SharedKeys.v27880, maskMove56), (EN.Certificate.SharedKeys.v29004, maskMove75), (EN.Certificate.SharedKeys.v29047, maskMove57), (EN.Certificate.SharedKeys.v29110, maskMove89), (EN.Certificate.SharedKeys.v29176, maskMove58), (EN.Certificate.SharedKeys.v29242, maskMove76), (EN.Certificate.SharedKeys.v29320, maskMove59), (EN.Certificate.SharedKeys.v29386, maskMove85), (EN.Certificate.SharedKeys.v29464, maskMove60), (EN.Certificate.SharedKeys.v29542, maskMove77), (EN.Certificate.SharedKeys.v29633, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-240173) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00631, maskMove93), (EN.Certificate.SharedKeys.v01554, maskMove0), (EN.Certificate.SharedKeys.v01804, maskMove94), (EN.Certificate.SharedKeys.v02836, maskMove95), (EN.Certificate.SharedKeys.v03388, maskMove96), (EN.Certificate.SharedKeys.v02838, maskMove97), (EN.Certificate.SharedKeys.v03390, maskMove98), (EN.Certificate.SharedKeys.v03546, maskMove99), (EN.Certificate.SharedKeys.v03727, maskMove100)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (13217) 16777216, #[(⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00625, maskMove93), (EN.Certificate.SharedKeys.v02126, maskMove101), (EN.Certificate.SharedKeys.v02838, maskMove97), (EN.Certificate.SharedKeys.v03047, maskMove102), (EN.Certificate.SharedKeys.v03390, maskMove98), (EN.Certificate.SharedKeys.v03160, maskMove103), (EN.Certificate.SharedKeys.v03546, maskMove99), (EN.Certificate.SharedKeys.v03624, maskMove104), (EN.Certificate.SharedKeys.v03727, maskMove100)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-751059) 16777216, #[(⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00628, maskMove93), (EN.Certificate.SharedKeys.v01687, maskMove105), (EN.Certificate.SharedKeys.v01804, maskMove94), (EN.Certificate.SharedKeys.v03045, maskMove106), (EN.Certificate.SharedKeys.v03388, maskMove96), (EN.Certificate.SharedKeys.v03047, maskMove102), (EN.Certificate.SharedKeys.v03390, maskMove98), (EN.Certificate.SharedKeys.v03624, maskMove104), (EN.Certificate.SharedKeys.v03727, maskMove100)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3353789) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00626, maskMove93), (EN.Certificate.SharedKeys.v02119, maskMove107), (EN.Certificate.SharedKeys.v02836, maskMove95), (EN.Certificate.SharedKeys.v03045, maskMove106), (EN.Certificate.SharedKeys.v03388, maskMove96), (EN.Certificate.SharedKeys.v03160, maskMove103), (EN.Certificate.SharedKeys.v03546, maskMove99), (EN.Certificate.SharedKeys.v03624, maskMove104), (EN.Certificate.SharedKeys.v03727, maskMove100)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (10403) 67108864, #[(⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02121, maskMove108), (EN.Certificate.SharedKeys.v05233, maskMove109), (EN.Certificate.SharedKeys.v06443, maskMove110), (EN.Certificate.SharedKeys.v07509, maskMove111), (EN.Certificate.SharedKeys.v08954, maskMove112), (EN.Certificate.SharedKeys.v08682, maskMove113), (EN.Certificate.SharedKeys.v09201, maskMove114), (EN.Certificate.SharedKeys.v12047, maskMove115), (EN.Certificate.SharedKeys.v12166, maskMove116), (EN.Certificate.SharedKeys.v09875, maskMove117), (EN.Certificate.SharedKeys.v12663, maskMove118), (EN.Certificate.SharedKeys.v11014, maskMove119), (EN.Certificate.SharedKeys.v13432, maskMove120), (EN.Certificate.SharedKeys.v13502, maskMove121), (EN.Certificate.SharedKeys.v13705, maskMove122), (EN.Certificate.SharedKeys.v13996, maskMove123), (EN.Certificate.SharedKeys.v14272, maskMove124)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-672549) 67108864, #[(⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02126, maskMove108), (EN.Certificate.SharedKeys.v04588, maskMove125), (EN.Certificate.SharedKeys.v06443, maskMove110), (EN.Certificate.SharedKeys.v06505, maskMove126), (EN.Certificate.SharedKeys.v08954, maskMove112), (EN.Certificate.SharedKeys.v06686, maskMove127), (EN.Certificate.SharedKeys.v09201, maskMove114), (EN.Certificate.SharedKeys.v09261, maskMove128), (EN.Certificate.SharedKeys.v12166, maskMove116), (EN.Certificate.SharedKeys.v12399, maskMove129), (EN.Certificate.SharedKeys.v12663, maskMove118), (EN.Certificate.SharedKeys.v12706, maskMove130), (EN.Certificate.SharedKeys.v13432, maskMove120), (EN.Certificate.SharedKeys.v12911, maskMove131), (EN.Certificate.SharedKeys.v13705, maskMove122), (EN.Certificate.SharedKeys.v13764, maskMove132), (EN.Certificate.SharedKeys.v14272, maskMove124)]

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
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-816041) 67108864, #[(⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02120, maskMove108), (EN.Certificate.SharedKeys.v05385, maskMove133), (EN.Certificate.SharedKeys.v06505, maskMove126), (EN.Certificate.SharedKeys.v07509, maskMove111), (EN.Certificate.SharedKeys.v08954, maskMove112), (EN.Certificate.SharedKeys.v08750, maskMove134), (EN.Certificate.SharedKeys.v09261, maskMove128), (EN.Certificate.SharedKeys.v12047, maskMove115), (EN.Certificate.SharedKeys.v12166, maskMove116), (EN.Certificate.SharedKeys.v09993, maskMove135), (EN.Certificate.SharedKeys.v12706, maskMove130), (EN.Certificate.SharedKeys.v11014, maskMove119), (EN.Certificate.SharedKeys.v13432, maskMove120), (EN.Certificate.SharedKeys.v13561, maskMove136), (EN.Certificate.SharedKeys.v13764, maskMove132), (EN.Certificate.SharedKeys.v13996, maskMove123), (EN.Certificate.SharedKeys.v14272, maskMove124)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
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
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (170045) 67108864, #[(⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02119, maskMove0), (EN.Certificate.SharedKeys.v05844, maskMove1), (EN.Certificate.SharedKeys.v06686, maskMove2), (EN.Certificate.SharedKeys.v08682, maskMove3), (EN.Certificate.SharedKeys.v09201, maskMove4), (EN.Certificate.SharedKeys.v08750, maskMove5), (EN.Certificate.SharedKeys.v09261, maskMove6), (EN.Certificate.SharedKeys.v12047, maskMove7), (EN.Certificate.SharedKeys.v12166, maskMove8), (EN.Certificate.SharedKeys.v12783, maskMove9), (EN.Certificate.SharedKeys.v12911, maskMove10), (EN.Certificate.SharedKeys.v13502, maskMove11), (EN.Certificate.SharedKeys.v13705, maskMove12), (EN.Certificate.SharedKeys.v13561, maskMove13), (EN.Certificate.SharedKeys.v13764, maskMove14), (EN.Certificate.SharedKeys.v13996, maskMove15), (EN.Certificate.SharedKeys.v14272, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-287185) 8388608, #[(⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02118, maskMove0), (EN.Certificate.SharedKeys.v08628, maskMove17), (EN.Certificate.SharedKeys.v12399, maskMove18), (EN.Certificate.SharedKeys.v09875, maskMove19), (EN.Certificate.SharedKeys.v12663, maskMove20), (EN.Certificate.SharedKeys.v09993, maskMove21), (EN.Certificate.SharedKeys.v12706, maskMove22), (EN.Certificate.SharedKeys.v11014, maskMove23), (EN.Certificate.SharedKeys.v13432, maskMove24), (EN.Certificate.SharedKeys.v12783, maskMove9), (EN.Certificate.SharedKeys.v12911, maskMove10), (EN.Certificate.SharedKeys.v13502, maskMove11), (EN.Certificate.SharedKeys.v13705, maskMove12), (EN.Certificate.SharedKeys.v13561, maskMove13), (EN.Certificate.SharedKeys.v13764, maskMove14), (EN.Certificate.SharedKeys.v13996, maskMove15), (EN.Certificate.SharedKeys.v14272, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2339555) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01554, maskMove25), (EN.Certificate.SharedKeys.v04158, maskMove26), (EN.Certificate.SharedKeys.v04403, maskMove27), (EN.Certificate.SharedKeys.v05701, maskMove28), (EN.Certificate.SharedKeys.v06870, maskMove29), (EN.Certificate.SharedKeys.v05703, maskMove30), (EN.Certificate.SharedKeys.v06872, maskMove31), (EN.Certificate.SharedKeys.v08487, maskMove32), (EN.Certificate.SharedKeys.v09410, maskMove33), (EN.Certificate.SharedKeys.v07363, maskMove34), (EN.Certificate.SharedKeys.v07989, maskMove35), (EN.Certificate.SharedKeys.v10119, maskMove36), (EN.Certificate.SharedKeys.v10801, maskMove37), (EN.Certificate.SharedKeys.v10120, maskMove38), (EN.Certificate.SharedKeys.v10802, maskMove39), (EN.Certificate.SharedKeys.v11349, maskMove40), (EN.Certificate.SharedKeys.v11689, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-100761) 4194304, #[(⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01546, maskMove25), (EN.Certificate.SharedKeys.v05232, maskMove42), (EN.Certificate.SharedKeys.v05703, maskMove30), (EN.Certificate.SharedKeys.v06470, maskMove43), (EN.Certificate.SharedKeys.v06872, maskMove31), (EN.Certificate.SharedKeys.v08348, maskMove44), (EN.Certificate.SharedKeys.v08487, maskMove32), (EN.Certificate.SharedKeys.v09226, maskMove45), (EN.Certificate.SharedKeys.v09410, maskMove33), (EN.Certificate.SharedKeys.v09872, maskMove46), (EN.Certificate.SharedKeys.v10120, maskMove38), (EN.Certificate.SharedKeys.v10491, maskMove47), (EN.Certificate.SharedKeys.v10802, maskMove39), (EN.Certificate.SharedKeys.v11124, maskMove48), (EN.Certificate.SharedKeys.v11349, maskMove40), (EN.Certificate.SharedKeys.v11534, maskMove49), (EN.Certificate.SharedKeys.v11689, maskMove41)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (423349) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01550, maskMove25), (EN.Certificate.SharedKeys.v04282, maskMove50), (EN.Certificate.SharedKeys.v04403, maskMove27), (EN.Certificate.SharedKeys.v06468, maskMove51), (EN.Certificate.SharedKeys.v06870, maskMove29), (EN.Certificate.SharedKeys.v06470, maskMove43), (EN.Certificate.SharedKeys.v06872, maskMove31), (EN.Certificate.SharedKeys.v09226, maskMove45), (EN.Certificate.SharedKeys.v09410, maskMove33), (EN.Certificate.SharedKeys.v07686, maskMove52), (EN.Certificate.SharedKeys.v07989, maskMove35), (EN.Certificate.SharedKeys.v10489, maskMove53), (EN.Certificate.SharedKeys.v10801, maskMove37), (EN.Certificate.SharedKeys.v10491, maskMove47), (EN.Certificate.SharedKeys.v10802, maskMove39), (EN.Certificate.SharedKeys.v11534, maskMove49), (EN.Certificate.SharedKeys.v11689, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3116119) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01547, maskMove25), (EN.Certificate.SharedKeys.v05230, maskMove54), (EN.Certificate.SharedKeys.v05701, maskMove28), (EN.Certificate.SharedKeys.v06468, maskMove51), (EN.Certificate.SharedKeys.v06870, maskMove29), (EN.Certificate.SharedKeys.v08348, maskMove44), (EN.Certificate.SharedKeys.v08487, maskMove32), (EN.Certificate.SharedKeys.v09226, maskMove45), (EN.Certificate.SharedKeys.v09410, maskMove33), (EN.Certificate.SharedKeys.v09870, maskMove55), (EN.Certificate.SharedKeys.v10119, maskMove36), (EN.Certificate.SharedKeys.v10489, maskMove53), (EN.Certificate.SharedKeys.v10801, maskMove37), (EN.Certificate.SharedKeys.v11124, maskMove48), (EN.Certificate.SharedKeys.v11349, maskMove40), (EN.Certificate.SharedKeys.v11534, maskMove49), (EN.Certificate.SharedKeys.v11689, maskMove41)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-18239) 16777216, #[(⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01545, maskMove25), (EN.Certificate.SharedKeys.v07163, maskMove56), (EN.Certificate.SharedKeys.v07363, maskMove34), (EN.Certificate.SharedKeys.v07686, maskMove52), (EN.Certificate.SharedKeys.v07989, maskMove35), (EN.Certificate.SharedKeys.v09870, maskMove55), (EN.Certificate.SharedKeys.v10119, maskMove36), (EN.Certificate.SharedKeys.v10489, maskMove53), (EN.Certificate.SharedKeys.v10801, maskMove37), (EN.Certificate.SharedKeys.v09872, maskMove46), (EN.Certificate.SharedKeys.v10120, maskMove38), (EN.Certificate.SharedKeys.v10491, maskMove47), (EN.Certificate.SharedKeys.v10802, maskMove39), (EN.Certificate.SharedKeys.v11124, maskMove48), (EN.Certificate.SharedKeys.v11349, maskMove40), (EN.Certificate.SharedKeys.v11534, maskMove49), (EN.Certificate.SharedKeys.v11689, maskMove41)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (313717) 33554432, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05233, maskMove57), (EN.Certificate.SharedKeys.v16306, maskMove58), (EN.Certificate.SharedKeys.v16971, maskMove59), (EN.Certificate.SharedKeys.v17088, maskMove60), (EN.Certificate.SharedKeys.v18560, maskMove61), (EN.Certificate.SharedKeys.v18156, maskMove62), (EN.Certificate.SharedKeys.v18887, maskMove63), (EN.Certificate.SharedKeys.v21991, maskMove64), (EN.Certificate.SharedKeys.v22614, maskMove65), (EN.Certificate.SharedKeys.v18309, maskMove66), (EN.Certificate.SharedKeys.v22283, maskMove67), (EN.Certificate.SharedKeys.v19234, maskMove68), (EN.Certificate.SharedKeys.v22853, maskMove69), (EN.Certificate.SharedKeys.v25697, maskMove70), (EN.Certificate.SharedKeys.v25922, maskMove71), (EN.Certificate.SharedKeys.v26238, maskMove72), (EN.Certificate.SharedKeys.v26919, maskMove73), (EN.Certificate.SharedKeys.v24180, maskMove74), (EN.Certificate.SharedKeys.v24241, maskMove75), (EN.Certificate.SharedKeys.v24814, maskMove76), (EN.Certificate.SharedKeys.v26463, maskMove77), (EN.Certificate.SharedKeys.v26546, maskMove78), (EN.Certificate.SharedKeys.v26657, maskMove79), (EN.Certificate.SharedKeys.v28203, maskMove80), (EN.Certificate.SharedKeys.v28967, maskMove81), (EN.Certificate.SharedKeys.v27575, maskMove82), (EN.Certificate.SharedKeys.v28389, maskMove83), (EN.Certificate.SharedKeys.v27890, maskMove84), (EN.Certificate.SharedKeys.v29058, maskMove85), (EN.Certificate.SharedKeys.v29177, maskMove86), (EN.Certificate.SharedKeys.v29321, maskMove87), (EN.Certificate.SharedKeys.v29465, maskMove88), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (432083) 67108864, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05232, maskMove57), (EN.Certificate.SharedKeys.v16441, maskMove90), (EN.Certificate.SharedKeys.v16971, maskMove59), (EN.Certificate.SharedKeys.v18408, maskMove91), (EN.Certificate.SharedKeys.v18560, maskMove61), (EN.Certificate.SharedKeys.v18471, maskMove92), (EN.Certificate.SharedKeys.v18887, maskMove63), (EN.Certificate.SharedKeys.v22549, maskMove93), (EN.Certificate.SharedKeys.v22614, maskMove65), (EN.Certificate.SharedKeys.v22117, maskMove94), (EN.Certificate.SharedKeys.v22283, maskMove67), (EN.Certificate.SharedKeys.v22765, maskMove95), (EN.Certificate.SharedKeys.v22853, maskMove69), (EN.Certificate.SharedKeys.v25866, maskMove96), (EN.Certificate.SharedKeys.v25922, maskMove71), (EN.Certificate.SharedKeys.v26841, maskMove97), (EN.Certificate.SharedKeys.v26919, maskMove73), (EN.Certificate.SharedKeys.v22233, maskMove98), (EN.Certificate.SharedKeys.v24241, maskMove75), (EN.Certificate.SharedKeys.v25789, maskMove99), (EN.Certificate.SharedKeys.v26463, maskMove77), (EN.Certificate.SharedKeys.v26110, maskMove100), (EN.Certificate.SharedKeys.v26657, maskMove79), (EN.Certificate.SharedKeys.v28921, maskMove101), (EN.Certificate.SharedKeys.v28967, maskMove81), (EN.Certificate.SharedKeys.v28323, maskMove102), (EN.Certificate.SharedKeys.v28389, maskMove83), (EN.Certificate.SharedKeys.v29015, maskMove103), (EN.Certificate.SharedKeys.v29058, maskMove85), (EN.Certificate.SharedKeys.v29243, maskMove104), (EN.Certificate.SharedKeys.v29321, maskMove87), (EN.Certificate.SharedKeys.v29543, maskMove105), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1573639) 67108864, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05231, maskMove57), (EN.Certificate.SharedKeys.v16881, maskMove106), (EN.Certificate.SharedKeys.v17088, maskMove60), (EN.Certificate.SharedKeys.v18408, maskMove91), (EN.Certificate.SharedKeys.v18560, maskMove61), (EN.Certificate.SharedKeys.v21860, maskMove107), (EN.Certificate.SharedKeys.v21991, maskMove64), (EN.Certificate.SharedKeys.v22549, maskMove93), (EN.Certificate.SharedKeys.v22614, maskMove65), (EN.Certificate.SharedKeys.v19063, maskMove108), (EN.Certificate.SharedKeys.v19234, maskMove68), (EN.Certificate.SharedKeys.v22765, maskMove95), (EN.Certificate.SharedKeys.v22853, maskMove69), (EN.Certificate.SharedKeys.v26172, maskMove109), (EN.Certificate.SharedKeys.v26238, maskMove72), (EN.Certificate.SharedKeys.v26841, maskMove97), (EN.Certificate.SharedKeys.v26919, maskMove73), (EN.Certificate.SharedKeys.v24656, maskMove110), (EN.Certificate.SharedKeys.v24814, maskMove76), (EN.Certificate.SharedKeys.v25789, maskMove99), (EN.Certificate.SharedKeys.v26463, maskMove77), (EN.Certificate.SharedKeys.v28137, maskMove111), (EN.Certificate.SharedKeys.v28203, maskMove80), (EN.Certificate.SharedKeys.v28921, maskMove101), (EN.Certificate.SharedKeys.v28967, maskMove81), (EN.Certificate.SharedKeys.v27824, maskMove112), (EN.Certificate.SharedKeys.v27890, maskMove84), (EN.Certificate.SharedKeys.v29015, maskMove103), (EN.Certificate.SharedKeys.v29058, maskMove85), (EN.Certificate.SharedKeys.v29387, maskMove113), (EN.Certificate.SharedKeys.v29465, maskMove88), (EN.Certificate.SharedKeys.v29543, maskMove105), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-427945) 33554432, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05230, maskMove57), (EN.Certificate.SharedKeys.v17943, maskMove114), (EN.Certificate.SharedKeys.v18156, maskMove62), (EN.Certificate.SharedKeys.v18471, maskMove92), (EN.Certificate.SharedKeys.v18887, maskMove63), (EN.Certificate.SharedKeys.v21860, maskMove107), (EN.Certificate.SharedKeys.v21991, maskMove64), (EN.Certificate.SharedKeys.v22549, maskMove93), (EN.Certificate.SharedKeys.v22614, maskMove65), (EN.Certificate.SharedKeys.v25669, maskMove115), (EN.Certificate.SharedKeys.v25697, maskMove70), (EN.Certificate.SharedKeys.v25866, maskMove96), (EN.Certificate.SharedKeys.v25922, maskMove71), (EN.Certificate.SharedKeys.v26172, maskMove109), (EN.Certificate.SharedKeys.v26238, maskMove72), (EN.Certificate.SharedKeys.v26841, maskMove97), (EN.Certificate.SharedKeys.v26919, maskMove73), (EN.Certificate.SharedKeys.v25985, maskMove116), (EN.Certificate.SharedKeys.v26546, maskMove78), (EN.Certificate.SharedKeys.v26110, maskMove100), (EN.Certificate.SharedKeys.v26657, maskMove79), (EN.Certificate.SharedKeys.v28137, maskMove111), (EN.Certificate.SharedKeys.v28203, maskMove80), (EN.Certificate.SharedKeys.v28921, maskMove101), (EN.Certificate.SharedKeys.v28967, maskMove81), (EN.Certificate.SharedKeys.v29111, maskMove117), (EN.Certificate.SharedKeys.v29177, maskMove86), (EN.Certificate.SharedKeys.v29243, maskMove104), (EN.Certificate.SharedKeys.v29321, maskMove87), (EN.Certificate.SharedKeys.v29387, maskMove113), (EN.Certificate.SharedKeys.v29465, maskMove88), (EN.Certificate.SharedKeys.v29543, maskMove105), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-76775) 16777216, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05229, maskMove57), (EN.Certificate.SharedKeys.v18128, maskMove118), (EN.Certificate.SharedKeys.v18309, maskMove66), (EN.Certificate.SharedKeys.v22117, maskMove94), (EN.Certificate.SharedKeys.v22283, maskMove67), (EN.Certificate.SharedKeys.v19063, maskMove108), (EN.Certificate.SharedKeys.v19234, maskMove68), (EN.Certificate.SharedKeys.v22765, maskMove95), (EN.Certificate.SharedKeys.v22853, maskMove69), (EN.Certificate.SharedKeys.v25669, maskMove115), (EN.Certificate.SharedKeys.v25697, maskMove70), (EN.Certificate.SharedKeys.v25866, maskMove96), (EN.Certificate.SharedKeys.v25922, maskMove71), (EN.Certificate.SharedKeys.v26172, maskMove109), (EN.Certificate.SharedKeys.v26238, maskMove72), (EN.Certificate.SharedKeys.v26841, maskMove97), (EN.Certificate.SharedKeys.v26919, maskMove73), (EN.Certificate.SharedKeys.v27520, maskMove119), (EN.Certificate.SharedKeys.v27575, maskMove82), (EN.Certificate.SharedKeys.v28323, maskMove102), (EN.Certificate.SharedKeys.v28389, maskMove83), (EN.Certificate.SharedKeys.v27824, maskMove112), (EN.Certificate.SharedKeys.v27890, maskMove84), (EN.Certificate.SharedKeys.v29015, maskMove103), (EN.Certificate.SharedKeys.v29058, maskMove85), (EN.Certificate.SharedKeys.v29111, maskMove117), (EN.Certificate.SharedKeys.v29177, maskMove86), (EN.Certificate.SharedKeys.v29243, maskMove104), (EN.Certificate.SharedKeys.v29321, maskMove87), (EN.Certificate.SharedKeys.v29387, maskMove113), (EN.Certificate.SharedKeys.v29465, maskMove88), (EN.Certificate.SharedKeys.v29543, maskMove105), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-786251) 67108864, #[(⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05228, maskMove57), (EN.Certificate.SharedKeys.v21828, maskMove120), (EN.Certificate.SharedKeys.v24180, maskMove74), (EN.Certificate.SharedKeys.v22233, maskMove98), (EN.Certificate.SharedKeys.v24241, maskMove75), (EN.Certificate.SharedKeys.v24656, maskMove110), (EN.Certificate.SharedKeys.v24814, maskMove76), (EN.Certificate.SharedKeys.v25789, maskMove99), (EN.Certificate.SharedKeys.v26463, maskMove77), (EN.Certificate.SharedKeys.v25985, maskMove116), (EN.Certificate.SharedKeys.v26546, maskMove78), (EN.Certificate.SharedKeys.v26110, maskMove100), (EN.Certificate.SharedKeys.v26657, maskMove79), (EN.Certificate.SharedKeys.v28137, maskMove111), (EN.Certificate.SharedKeys.v28203, maskMove80), (EN.Certificate.SharedKeys.v28921, maskMove101), (EN.Certificate.SharedKeys.v28967, maskMove81), (EN.Certificate.SharedKeys.v27520, maskMove119), (EN.Certificate.SharedKeys.v27575, maskMove82), (EN.Certificate.SharedKeys.v28323, maskMove102), (EN.Certificate.SharedKeys.v28389, maskMove83), (EN.Certificate.SharedKeys.v27824, maskMove112), (EN.Certificate.SharedKeys.v27890, maskMove84), (EN.Certificate.SharedKeys.v29015, maskMove103), (EN.Certificate.SharedKeys.v29058, maskMove85), (EN.Certificate.SharedKeys.v29111, maskMove117), (EN.Certificate.SharedKeys.v29177, maskMove86), (EN.Certificate.SharedKeys.v29243, maskMove104), (EN.Certificate.SharedKeys.v29321, maskMove87), (EN.Certificate.SharedKeys.v29387, maskMove113), (EN.Certificate.SharedKeys.v29465, maskMove88), (EN.Certificate.SharedKeys.v29543, maskMove105), (EN.Certificate.SharedKeys.v29634, maskMove89)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (101019) 8388608, #[(⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01575, maskMove25), (EN.Certificate.SharedKeys.v04165, maskMove26), (EN.Certificate.SharedKeys.v04409, maskMove27), (EN.Certificate.SharedKeys.v05717, maskMove28), (EN.Certificate.SharedKeys.v06879, maskMove29), (EN.Certificate.SharedKeys.v05755, maskMove30), (EN.Certificate.SharedKeys.v06918, maskMove31), (EN.Certificate.SharedKeys.v08498, maskMove32), (EN.Certificate.SharedKeys.v09416, maskMove33), (EN.Certificate.SharedKeys.v07338, maskMove34), (EN.Certificate.SharedKeys.v07957, maskMove35), (EN.Certificate.SharedKeys.v10120, maskMove121), (EN.Certificate.SharedKeys.v10802, maskMove122), (EN.Certificate.SharedKeys.v10146, maskMove123), (EN.Certificate.SharedKeys.v10833, maskMove124), (EN.Certificate.SharedKeys.v11356, maskMove40), (EN.Certificate.SharedKeys.v11696, maskMove41)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1086247) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01566, maskMove25), (EN.Certificate.SharedKeys.v05239, maskMove54), (EN.Certificate.SharedKeys.v05717, maskMove28), (EN.Certificate.SharedKeys.v06477, maskMove51), (EN.Certificate.SharedKeys.v06879, maskMove29), (EN.Certificate.SharedKeys.v08362, maskMove44), (EN.Certificate.SharedKeys.v08498, maskMove32), (EN.Certificate.SharedKeys.v09233, maskMove45), (EN.Certificate.SharedKeys.v09416, maskMove33), (EN.Certificate.SharedKeys.v09865, maskMove55), (EN.Certificate.SharedKeys.v10120, maskMove121), (EN.Certificate.SharedKeys.v10484, maskMove53), (EN.Certificate.SharedKeys.v10802, maskMove122), (EN.Certificate.SharedKeys.v11131, maskMove48), (EN.Certificate.SharedKeys.v11356, maskMove40), (EN.Certificate.SharedKeys.v11541, maskMove49), (EN.Certificate.SharedKeys.v11696, maskMove41)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (721649) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01570, maskMove25), (EN.Certificate.SharedKeys.v04289, maskMove50), (EN.Certificate.SharedKeys.v04409, maskMove27), (EN.Certificate.SharedKeys.v06477, maskMove51), (EN.Certificate.SharedKeys.v06879, maskMove29), (EN.Certificate.SharedKeys.v06517, maskMove43), (EN.Certificate.SharedKeys.v06918, maskMove31), (EN.Certificate.SharedKeys.v09233, maskMove45), (EN.Certificate.SharedKeys.v09416, maskMove33), (EN.Certificate.SharedKeys.v07656, maskMove52), (EN.Certificate.SharedKeys.v07957, maskMove35), (EN.Certificate.SharedKeys.v10484, maskMove53), (EN.Certificate.SharedKeys.v10802, maskMove122), (EN.Certificate.SharedKeys.v10538, maskMove47), (EN.Certificate.SharedKeys.v10833, maskMove124), (EN.Certificate.SharedKeys.v11541, maskMove49), (EN.Certificate.SharedKeys.v11696, maskMove41)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3715121) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01565, maskMove0), (EN.Certificate.SharedKeys.v05314, maskMove1), (EN.Certificate.SharedKeys.v05755, maskMove2), (EN.Certificate.SharedKeys.v06517, maskMove3), (EN.Certificate.SharedKeys.v06918, maskMove4), (EN.Certificate.SharedKeys.v08362, maskMove5), (EN.Certificate.SharedKeys.v08498, maskMove6), (EN.Certificate.SharedKeys.v09233, maskMove7), (EN.Certificate.SharedKeys.v09416, maskMove8), (EN.Certificate.SharedKeys.v09912, maskMove9), (EN.Certificate.SharedKeys.v10146, maskMove10), (EN.Certificate.SharedKeys.v10538, maskMove11), (EN.Certificate.SharedKeys.v10833, maskMove12), (EN.Certificate.SharedKeys.v11131, maskMove13), (EN.Certificate.SharedKeys.v11356, maskMove14), (EN.Certificate.SharedKeys.v11541, maskMove15), (EN.Certificate.SharedKeys.v11696, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (37305) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01564, maskMove0), (EN.Certificate.SharedKeys.v07137, maskMove17), (EN.Certificate.SharedKeys.v07338, maskMove18), (EN.Certificate.SharedKeys.v07656, maskMove19), (EN.Certificate.SharedKeys.v07957, maskMove20), (EN.Certificate.SharedKeys.v09865, maskMove21), (EN.Certificate.SharedKeys.v10120, maskMove22), (EN.Certificate.SharedKeys.v10484, maskMove23), (EN.Certificate.SharedKeys.v10802, maskMove24), (EN.Certificate.SharedKeys.v09912, maskMove9), (EN.Certificate.SharedKeys.v10146, maskMove10), (EN.Certificate.SharedKeys.v10538, maskMove11), (EN.Certificate.SharedKeys.v10833, maskMove12), (EN.Certificate.SharedKeys.v11131, maskMove13), (EN.Certificate.SharedKeys.v11356, maskMove14), (EN.Certificate.SharedKeys.v11541, maskMove15), (EN.Certificate.SharedKeys.v11696, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-131777) 8388608, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05240, maskMove25), (EN.Certificate.SharedKeys.v16307, maskMove26), (EN.Certificate.SharedKeys.v16973, maskMove27), (EN.Certificate.SharedKeys.v17089, maskMove28), (EN.Certificate.SharedKeys.v18561, maskMove29), (EN.Certificate.SharedKeys.v18159, maskMove30), (EN.Certificate.SharedKeys.v18889, maskMove31), (EN.Certificate.SharedKeys.v21992, maskMove32), (EN.Certificate.SharedKeys.v22615, maskMove33), (EN.Certificate.SharedKeys.v18310, maskMove34), (EN.Certificate.SharedKeys.v22284, maskMove35), (EN.Certificate.SharedKeys.v19235, maskMove36), (EN.Certificate.SharedKeys.v22854, maskMove37), (EN.Certificate.SharedKeys.v25699, maskMove38), (EN.Certificate.SharedKeys.v25924, maskMove39), (EN.Certificate.SharedKeys.v26239, maskMove40), (EN.Certificate.SharedKeys.v26920, maskMove41), (EN.Certificate.SharedKeys.v24179, maskMove42), (EN.Certificate.SharedKeys.v24241, maskMove43), (EN.Certificate.SharedKeys.v24813, maskMove44), (EN.Certificate.SharedKeys.v26463, maskMove45), (EN.Certificate.SharedKeys.v26548, maskMove46), (EN.Certificate.SharedKeys.v26659, maskMove47), (EN.Certificate.SharedKeys.v28204, maskMove48), (EN.Certificate.SharedKeys.v28968, maskMove49), (EN.Certificate.SharedKeys.v27576, maskMove50), (EN.Certificate.SharedKeys.v28390, maskMove51), (EN.Certificate.SharedKeys.v27891, maskMove52), (EN.Certificate.SharedKeys.v29059, maskMove53), (EN.Certificate.SharedKeys.v29178, maskMove54), (EN.Certificate.SharedKeys.v29322, maskMove55), (EN.Certificate.SharedKeys.v29466, maskMove56), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (191837) 8388608, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05239, maskMove25), (EN.Certificate.SharedKeys.v16442, maskMove58), (EN.Certificate.SharedKeys.v16973, maskMove27), (EN.Certificate.SharedKeys.v18409, maskMove59), (EN.Certificate.SharedKeys.v18561, maskMove29), (EN.Certificate.SharedKeys.v18473, maskMove60), (EN.Certificate.SharedKeys.v18889, maskMove31), (EN.Certificate.SharedKeys.v22550, maskMove61), (EN.Certificate.SharedKeys.v22615, maskMove33), (EN.Certificate.SharedKeys.v22118, maskMove62), (EN.Certificate.SharedKeys.v22284, maskMove35), (EN.Certificate.SharedKeys.v22766, maskMove63), (EN.Certificate.SharedKeys.v22854, maskMove37), (EN.Certificate.SharedKeys.v25868, maskMove64), (EN.Certificate.SharedKeys.v25924, maskMove39), (EN.Certificate.SharedKeys.v26842, maskMove65), (EN.Certificate.SharedKeys.v26920, maskMove41), (EN.Certificate.SharedKeys.v22230, maskMove66), (EN.Certificate.SharedKeys.v24241, maskMove43), (EN.Certificate.SharedKeys.v25788, maskMove67), (EN.Certificate.SharedKeys.v26463, maskMove45), (EN.Certificate.SharedKeys.v26111, maskMove68), (EN.Certificate.SharedKeys.v26659, maskMove47), (EN.Certificate.SharedKeys.v28922, maskMove69), (EN.Certificate.SharedKeys.v28968, maskMove49), (EN.Certificate.SharedKeys.v28324, maskMove70), (EN.Certificate.SharedKeys.v28390, maskMove51), (EN.Certificate.SharedKeys.v29016, maskMove71), (EN.Certificate.SharedKeys.v29059, maskMove53), (EN.Certificate.SharedKeys.v29244, maskMove72), (EN.Certificate.SharedKeys.v29322, maskMove55), (EN.Certificate.SharedKeys.v29544, maskMove73), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3439775) 67108864, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05238, maskMove25), (EN.Certificate.SharedKeys.v16882, maskMove74), (EN.Certificate.SharedKeys.v17089, maskMove28), (EN.Certificate.SharedKeys.v18409, maskMove59), (EN.Certificate.SharedKeys.v18561, maskMove29), (EN.Certificate.SharedKeys.v21861, maskMove75), (EN.Certificate.SharedKeys.v21992, maskMove32), (EN.Certificate.SharedKeys.v22550, maskMove61), (EN.Certificate.SharedKeys.v22615, maskMove33), (EN.Certificate.SharedKeys.v19064, maskMove76), (EN.Certificate.SharedKeys.v19235, maskMove36), (EN.Certificate.SharedKeys.v22766, maskMove63), (EN.Certificate.SharedKeys.v22854, maskMove37), (EN.Certificate.SharedKeys.v26173, maskMove77), (EN.Certificate.SharedKeys.v26239, maskMove40), (EN.Certificate.SharedKeys.v26842, maskMove65), (EN.Certificate.SharedKeys.v26920, maskMove41), (EN.Certificate.SharedKeys.v24655, maskMove78), (EN.Certificate.SharedKeys.v24813, maskMove44), (EN.Certificate.SharedKeys.v25788, maskMove67), (EN.Certificate.SharedKeys.v26463, maskMove45), (EN.Certificate.SharedKeys.v28138, maskMove79), (EN.Certificate.SharedKeys.v28204, maskMove48), (EN.Certificate.SharedKeys.v28922, maskMove69), (EN.Certificate.SharedKeys.v28968, maskMove49), (EN.Certificate.SharedKeys.v27825, maskMove80), (EN.Certificate.SharedKeys.v27891, maskMove52), (EN.Certificate.SharedKeys.v29016, maskMove71), (EN.Certificate.SharedKeys.v29059, maskMove53), (EN.Certificate.SharedKeys.v29388, maskMove81), (EN.Certificate.SharedKeys.v29466, maskMove56), (EN.Certificate.SharedKeys.v29544, maskMove73), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-19785) 4194304, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05237, maskMove25), (EN.Certificate.SharedKeys.v17945, maskMove82), (EN.Certificate.SharedKeys.v18159, maskMove30), (EN.Certificate.SharedKeys.v18473, maskMove60), (EN.Certificate.SharedKeys.v18889, maskMove31), (EN.Certificate.SharedKeys.v21861, maskMove75), (EN.Certificate.SharedKeys.v21992, maskMove32), (EN.Certificate.SharedKeys.v22550, maskMove61), (EN.Certificate.SharedKeys.v22615, maskMove33), (EN.Certificate.SharedKeys.v25671, maskMove83), (EN.Certificate.SharedKeys.v25699, maskMove38), (EN.Certificate.SharedKeys.v25868, maskMove64), (EN.Certificate.SharedKeys.v25924, maskMove39), (EN.Certificate.SharedKeys.v26173, maskMove77), (EN.Certificate.SharedKeys.v26239, maskMove40), (EN.Certificate.SharedKeys.v26842, maskMove65), (EN.Certificate.SharedKeys.v26920, maskMove41), (EN.Certificate.SharedKeys.v25986, maskMove84), (EN.Certificate.SharedKeys.v26548, maskMove46), (EN.Certificate.SharedKeys.v26111, maskMove68), (EN.Certificate.SharedKeys.v26659, maskMove47), (EN.Certificate.SharedKeys.v28138, maskMove79), (EN.Certificate.SharedKeys.v28204, maskMove48), (EN.Certificate.SharedKeys.v28922, maskMove69), (EN.Certificate.SharedKeys.v28968, maskMove49), (EN.Certificate.SharedKeys.v29112, maskMove85), (EN.Certificate.SharedKeys.v29178, maskMove54), (EN.Certificate.SharedKeys.v29244, maskMove72), (EN.Certificate.SharedKeys.v29322, maskMove55), (EN.Certificate.SharedKeys.v29388, maskMove81), (EN.Certificate.SharedKeys.v29466, maskMove56), (EN.Certificate.SharedKeys.v29544, maskMove73), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (611517) 67108864, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05236, maskMove25), (EN.Certificate.SharedKeys.v18129, maskMove86), (EN.Certificate.SharedKeys.v18310, maskMove34), (EN.Certificate.SharedKeys.v22118, maskMove62), (EN.Certificate.SharedKeys.v22284, maskMove35), (EN.Certificate.SharedKeys.v19064, maskMove76), (EN.Certificate.SharedKeys.v19235, maskMove36), (EN.Certificate.SharedKeys.v22766, maskMove63), (EN.Certificate.SharedKeys.v22854, maskMove37), (EN.Certificate.SharedKeys.v25671, maskMove83), (EN.Certificate.SharedKeys.v25699, maskMove38), (EN.Certificate.SharedKeys.v25868, maskMove64), (EN.Certificate.SharedKeys.v25924, maskMove39), (EN.Certificate.SharedKeys.v26173, maskMove77), (EN.Certificate.SharedKeys.v26239, maskMove40), (EN.Certificate.SharedKeys.v26842, maskMove65), (EN.Certificate.SharedKeys.v26920, maskMove41), (EN.Certificate.SharedKeys.v27521, maskMove87), (EN.Certificate.SharedKeys.v27576, maskMove50), (EN.Certificate.SharedKeys.v28324, maskMove70), (EN.Certificate.SharedKeys.v28390, maskMove51), (EN.Certificate.SharedKeys.v27825, maskMove80), (EN.Certificate.SharedKeys.v27891, maskMove52), (EN.Certificate.SharedKeys.v29016, maskMove71), (EN.Certificate.SharedKeys.v29059, maskMove53), (EN.Certificate.SharedKeys.v29112, maskMove85), (EN.Certificate.SharedKeys.v29178, maskMove54), (EN.Certificate.SharedKeys.v29244, maskMove72), (EN.Certificate.SharedKeys.v29322, maskMove55), (EN.Certificate.SharedKeys.v29388, maskMove81), (EN.Certificate.SharedKeys.v29466, maskMove56), (EN.Certificate.SharedKeys.v29544, maskMove73), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (243875) 16777216, #[(⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05235, maskMove25), (EN.Certificate.SharedKeys.v21825, maskMove88), (EN.Certificate.SharedKeys.v24179, maskMove42), (EN.Certificate.SharedKeys.v22230, maskMove66), (EN.Certificate.SharedKeys.v24241, maskMove43), (EN.Certificate.SharedKeys.v24655, maskMove78), (EN.Certificate.SharedKeys.v24813, maskMove44), (EN.Certificate.SharedKeys.v25788, maskMove67), (EN.Certificate.SharedKeys.v26463, maskMove45), (EN.Certificate.SharedKeys.v25986, maskMove84), (EN.Certificate.SharedKeys.v26548, maskMove46), (EN.Certificate.SharedKeys.v26111, maskMove68), (EN.Certificate.SharedKeys.v26659, maskMove47), (EN.Certificate.SharedKeys.v28138, maskMove79), (EN.Certificate.SharedKeys.v28204, maskMove48), (EN.Certificate.SharedKeys.v28922, maskMove69), (EN.Certificate.SharedKeys.v28968, maskMove49), (EN.Certificate.SharedKeys.v27521, maskMove87), (EN.Certificate.SharedKeys.v27576, maskMove50), (EN.Certificate.SharedKeys.v28324, maskMove70), (EN.Certificate.SharedKeys.v28390, maskMove51), (EN.Certificate.SharedKeys.v27825, maskMove80), (EN.Certificate.SharedKeys.v27891, maskMove52), (EN.Certificate.SharedKeys.v29016, maskMove71), (EN.Certificate.SharedKeys.v29059, maskMove53), (EN.Certificate.SharedKeys.v29112, maskMove85), (EN.Certificate.SharedKeys.v29178, maskMove54), (EN.Certificate.SharedKeys.v29244, maskMove72), (EN.Certificate.SharedKeys.v29322, maskMove55), (EN.Certificate.SharedKeys.v29388, maskMove81), (EN.Certificate.SharedKeys.v29466, maskMove56), (EN.Certificate.SharedKeys.v29544, maskMove73), (EN.Certificate.SharedKeys.v29635, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-105193) 8388608, #[(⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00652, maskMove89), (EN.Certificate.SharedKeys.v01596, maskMove90), (EN.Certificate.SharedKeys.v01816, maskMove91), (EN.Certificate.SharedKeys.v02880, maskMove92), (EN.Certificate.SharedKeys.v03406, maskMove93), (EN.Certificate.SharedKeys.v03017, maskMove94), (EN.Certificate.SharedKeys.v03488, maskMove95), (EN.Certificate.SharedKeys.v03580, maskMove96), (EN.Certificate.SharedKeys.v03742, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4869863) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00649, maskMove89), (EN.Certificate.SharedKeys.v02063, maskMove98), (EN.Certificate.SharedKeys.v02874, maskMove99), (EN.Certificate.SharedKeys.v02880, maskMove92), (EN.Certificate.SharedKeys.v03406, maskMove93), (EN.Certificate.SharedKeys.v03123, maskMove100), (EN.Certificate.SharedKeys.v03573, maskMove101), (EN.Certificate.SharedKeys.v03580, maskMove96), (EN.Certificate.SharedKeys.v03742, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2775693) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00656, maskMove89), (EN.Certificate.SharedKeys.v01591, maskMove0), (EN.Certificate.SharedKeys.v01816, maskMove91), (EN.Certificate.SharedKeys.v02874, maskMove99), (EN.Certificate.SharedKeys.v03406, maskMove93), (EN.Certificate.SharedKeys.v03008, maskMove102), (EN.Certificate.SharedKeys.v03488, maskMove95), (EN.Certificate.SharedKeys.v03573, maskMove101), (EN.Certificate.SharedKeys.v03742, maskMove97)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2190635) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00648, maskMove89), (EN.Certificate.SharedKeys.v02268, maskMove103), (EN.Certificate.SharedKeys.v03008, maskMove102), (EN.Certificate.SharedKeys.v03017, maskMove94), (EN.Certificate.SharedKeys.v03488, maskMove95), (EN.Certificate.SharedKeys.v03123, maskMove100), (EN.Certificate.SharedKeys.v03573, maskMove101), (EN.Certificate.SharedKeys.v03580, maskMove96), (EN.Certificate.SharedKeys.v03742, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1195163) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02058, maskMove104), (EN.Certificate.SharedKeys.v05247, maskMove105), (EN.Certificate.SharedKeys.v06415, maskMove106), (EN.Certificate.SharedKeys.v07514, maskMove107), (EN.Certificate.SharedKeys.v08919, maskMove108), (EN.Certificate.SharedKeys.v08668, maskMove109), (EN.Certificate.SharedKeys.v09189, maskMove110), (EN.Certificate.SharedKeys.v12028, maskMove111), (EN.Certificate.SharedKeys.v12147, maskMove112), (EN.Certificate.SharedKeys.v09882, maskMove113), (EN.Certificate.SharedKeys.v12654, maskMove114), (EN.Certificate.SharedKeys.v11020, maskMove115), (EN.Certificate.SharedKeys.v13423, maskMove116), (EN.Certificate.SharedKeys.v13469, maskMove117), (EN.Certificate.SharedKeys.v13672, maskMove118), (EN.Certificate.SharedKeys.v13975, maskMove119), (EN.Certificate.SharedKeys.v14251, maskMove120)]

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
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-992427) 33554432, #[(⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02063, maskMove104), (EN.Certificate.SharedKeys.v04569, maskMove121), (EN.Certificate.SharedKeys.v06414, maskMove122), (EN.Certificate.SharedKeys.v06415, maskMove106), (EN.Certificate.SharedKeys.v08919, maskMove108), (EN.Certificate.SharedKeys.v06665, maskMove123), (EN.Certificate.SharedKeys.v09187, maskMove124), (EN.Certificate.SharedKeys.v09189, maskMove110), (EN.Certificate.SharedKeys.v12147, maskMove112), (EN.Certificate.SharedKeys.v12381, maskMove125), (EN.Certificate.SharedKeys.v12653, maskMove126), (EN.Certificate.SharedKeys.v12654, maskMove114), (EN.Certificate.SharedKeys.v13423, maskMove116), (EN.Certificate.SharedKeys.v12883, maskMove127), (EN.Certificate.SharedKeys.v13670, maskMove128), (EN.Certificate.SharedKeys.v13672, maskMove118), (EN.Certificate.SharedKeys.v14251, maskMove120)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3402747) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02059, maskMove104), (EN.Certificate.SharedKeys.v05245, maskMove129), (EN.Certificate.SharedKeys.v06414, maskMove122), (EN.Certificate.SharedKeys.v07514, maskMove107), (EN.Certificate.SharedKeys.v08919, maskMove108), (EN.Certificate.SharedKeys.v08666, maskMove130), (EN.Certificate.SharedKeys.v09187, maskMove124), (EN.Certificate.SharedKeys.v12028, maskMove111), (EN.Certificate.SharedKeys.v12147, maskMove112), (EN.Certificate.SharedKeys.v09881, maskMove131), (EN.Certificate.SharedKeys.v12653, maskMove126), (EN.Certificate.SharedKeys.v11020, maskMove115), (EN.Certificate.SharedKeys.v13423, maskMove116), (EN.Certificate.SharedKeys.v13467, maskMove132), (EN.Certificate.SharedKeys.v13670, maskMove128), (EN.Certificate.SharedKeys.v13975, maskMove119), (EN.Certificate.SharedKeys.v14251, maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2490201) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02057, maskMove104), (EN.Certificate.SharedKeys.v05831, maskMove133), (EN.Certificate.SharedKeys.v06665, maskMove123), (EN.Certificate.SharedKeys.v08666, maskMove130), (EN.Certificate.SharedKeys.v09187, maskMove124), (EN.Certificate.SharedKeys.v08668, maskMove109), (EN.Certificate.SharedKeys.v09189, maskMove110), (EN.Certificate.SharedKeys.v12028, maskMove111), (EN.Certificate.SharedKeys.v12147, maskMove112), (EN.Certificate.SharedKeys.v12755, maskMove134), (EN.Certificate.SharedKeys.v12883, maskMove127), (EN.Certificate.SharedKeys.v13467, maskMove132), (EN.Certificate.SharedKeys.v13670, maskMove128), (EN.Certificate.SharedKeys.v13469, maskMove117), (EN.Certificate.SharedKeys.v13672, maskMove118), (EN.Certificate.SharedKeys.v13975, maskMove119), (EN.Certificate.SharedKeys.v14251, maskMove120)]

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

end EN.Certificate.ReplayDegreeRows.Rows05296
end
