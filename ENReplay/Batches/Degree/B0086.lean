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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05504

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
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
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
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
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
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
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
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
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
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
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
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (203693) 33554432, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05322, maskMove0), (EN.Certificate.SharedKeys.v16884, maskMove1), (EN.Certificate.SharedKeys.v17096, maskMove2), (EN.Certificate.SharedKeys.v18415, maskMove3), (EN.Certificate.SharedKeys.v18586, maskMove4), (EN.Certificate.SharedKeys.v21877, maskMove5), (EN.Certificate.SharedKeys.v22007, maskMove6), (EN.Certificate.SharedKeys.v22557, maskMove7), (EN.Certificate.SharedKeys.v22632, maskMove8), (EN.Certificate.SharedKeys.v19072, maskMove9), (EN.Certificate.SharedKeys.v19243, maskMove10), (EN.Certificate.SharedKeys.v22775, maskMove11), (EN.Certificate.SharedKeys.v22863, maskMove12), (EN.Certificate.SharedKeys.v26185, maskMove13), (EN.Certificate.SharedKeys.v26251, maskMove14), (EN.Certificate.SharedKeys.v26866, maskMove15), (EN.Certificate.SharedKeys.v26944, maskMove16), (EN.Certificate.SharedKeys.v24659, maskMove17), (EN.Certificate.SharedKeys.v24836, maskMove18), (EN.Certificate.SharedKeys.v25798, maskMove19), (EN.Certificate.SharedKeys.v26472, maskMove20), (EN.Certificate.SharedKeys.v28159, maskMove21), (EN.Certificate.SharedKeys.v28225, maskMove22), (EN.Certificate.SharedKeys.v28943, maskMove23), (EN.Certificate.SharedKeys.v28989, maskMove24), (EN.Certificate.SharedKeys.v27837, maskMove25), (EN.Certificate.SharedKeys.v27903, maskMove26), (EN.Certificate.SharedKeys.v29027, maskMove27), (EN.Certificate.SharedKeys.v29070, maskMove28), (EN.Certificate.SharedKeys.v29400, maskMove29), (EN.Certificate.SharedKeys.v29478, maskMove30), (EN.Certificate.SharedKeys.v29556, maskMove31), (EN.Certificate.SharedKeys.v29647, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (138643) 67108864, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05321, maskMove0), (EN.Certificate.SharedKeys.v17948, maskMove33), (EN.Certificate.SharedKeys.v18168, maskMove34), (EN.Certificate.SharedKeys.v18479, maskMove35), (EN.Certificate.SharedKeys.v18896, maskMove36), (EN.Certificate.SharedKeys.v21877, maskMove5), (EN.Certificate.SharedKeys.v22007, maskMove6), (EN.Certificate.SharedKeys.v22557, maskMove7), (EN.Certificate.SharedKeys.v22632, maskMove8), (EN.Certificate.SharedKeys.v25676, maskMove37), (EN.Certificate.SharedKeys.v25708, maskMove38), (EN.Certificate.SharedKeys.v25879, maskMove39), (EN.Certificate.SharedKeys.v25935, maskMove40), (EN.Certificate.SharedKeys.v26185, maskMove13), (EN.Certificate.SharedKeys.v26251, maskMove14), (EN.Certificate.SharedKeys.v26866, maskMove15), (EN.Certificate.SharedKeys.v26944, maskMove16), (EN.Certificate.SharedKeys.v25993, maskMove41), (EN.Certificate.SharedKeys.v26555, maskMove42), (EN.Certificate.SharedKeys.v26127, maskMove43), (EN.Certificate.SharedKeys.v26676, maskMove44), (EN.Certificate.SharedKeys.v28159, maskMove21), (EN.Certificate.SharedKeys.v28225, maskMove22), (EN.Certificate.SharedKeys.v28943, maskMove23), (EN.Certificate.SharedKeys.v28989, maskMove24), (EN.Certificate.SharedKeys.v29124, maskMove45), (EN.Certificate.SharedKeys.v29190, maskMove46), (EN.Certificate.SharedKeys.v29256, maskMove47), (EN.Certificate.SharedKeys.v29334, maskMove48), (EN.Certificate.SharedKeys.v29400, maskMove29), (EN.Certificate.SharedKeys.v29478, maskMove30), (EN.Certificate.SharedKeys.v29556, maskMove31), (EN.Certificate.SharedKeys.v29647, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (153973) 33554432, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05320, maskMove0), (EN.Certificate.SharedKeys.v18138, maskMove49), (EN.Certificate.SharedKeys.v18324, maskMove50), (EN.Certificate.SharedKeys.v22125, maskMove51), (EN.Certificate.SharedKeys.v22300, maskMove52), (EN.Certificate.SharedKeys.v19072, maskMove9), (EN.Certificate.SharedKeys.v19243, maskMove10), (EN.Certificate.SharedKeys.v22775, maskMove11), (EN.Certificate.SharedKeys.v22863, maskMove12), (EN.Certificate.SharedKeys.v25676, maskMove37), (EN.Certificate.SharedKeys.v25708, maskMove38), (EN.Certificate.SharedKeys.v25879, maskMove39), (EN.Certificate.SharedKeys.v25935, maskMove40), (EN.Certificate.SharedKeys.v26185, maskMove13), (EN.Certificate.SharedKeys.v26251, maskMove14), (EN.Certificate.SharedKeys.v26866, maskMove15), (EN.Certificate.SharedKeys.v26944, maskMove16), (EN.Certificate.SharedKeys.v27531, maskMove53), (EN.Certificate.SharedKeys.v27586, maskMove54), (EN.Certificate.SharedKeys.v28336, maskMove55), (EN.Certificate.SharedKeys.v28402, maskMove56), (EN.Certificate.SharedKeys.v27837, maskMove25), (EN.Certificate.SharedKeys.v27903, maskMove26), (EN.Certificate.SharedKeys.v29027, maskMove27), (EN.Certificate.SharedKeys.v29070, maskMove28), (EN.Certificate.SharedKeys.v29124, maskMove45), (EN.Certificate.SharedKeys.v29190, maskMove46), (EN.Certificate.SharedKeys.v29256, maskMove47), (EN.Certificate.SharedKeys.v29334, maskMove48), (EN.Certificate.SharedKeys.v29400, maskMove29), (EN.Certificate.SharedKeys.v29478, maskMove30), (EN.Certificate.SharedKeys.v29556, maskMove31), (EN.Certificate.SharedKeys.v29647, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (52615) 8388608, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05319, maskMove0), (EN.Certificate.SharedKeys.v21835, maskMove57), (EN.Certificate.SharedKeys.v24187, maskMove58), (EN.Certificate.SharedKeys.v22241, maskMove59), (EN.Certificate.SharedKeys.v24249, maskMove60), (EN.Certificate.SharedKeys.v24659, maskMove17), (EN.Certificate.SharedKeys.v24836, maskMove18), (EN.Certificate.SharedKeys.v25798, maskMove19), (EN.Certificate.SharedKeys.v26472, maskMove20), (EN.Certificate.SharedKeys.v25993, maskMove41), (EN.Certificate.SharedKeys.v26555, maskMove42), (EN.Certificate.SharedKeys.v26127, maskMove43), (EN.Certificate.SharedKeys.v26676, maskMove44), (EN.Certificate.SharedKeys.v28159, maskMove21), (EN.Certificate.SharedKeys.v28225, maskMove22), (EN.Certificate.SharedKeys.v28943, maskMove23), (EN.Certificate.SharedKeys.v28989, maskMove24), (EN.Certificate.SharedKeys.v27531, maskMove53), (EN.Certificate.SharedKeys.v27586, maskMove54), (EN.Certificate.SharedKeys.v28336, maskMove55), (EN.Certificate.SharedKeys.v28402, maskMove56), (EN.Certificate.SharedKeys.v27837, maskMove25), (EN.Certificate.SharedKeys.v27903, maskMove26), (EN.Certificate.SharedKeys.v29027, maskMove27), (EN.Certificate.SharedKeys.v29070, maskMove28), (EN.Certificate.SharedKeys.v29124, maskMove45), (EN.Certificate.SharedKeys.v29190, maskMove46), (EN.Certificate.SharedKeys.v29256, maskMove47), (EN.Certificate.SharedKeys.v29334, maskMove48), (EN.Certificate.SharedKeys.v29400, maskMove29), (EN.Certificate.SharedKeys.v29478, maskMove30), (EN.Certificate.SharedKeys.v29556, maskMove31), (EN.Certificate.SharedKeys.v29647, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4097717) 67108864, #[(⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02195, maskMove61), (EN.Certificate.SharedKeys.v05331, maskMove62), (EN.Certificate.SharedKeys.v06569, maskMove63), (EN.Certificate.SharedKeys.v07558, maskMove64), (EN.Certificate.SharedKeys.v09026, maskMove65), (EN.Certificate.SharedKeys.v08773, maskMove66), (EN.Certificate.SharedKeys.v09282, maskMove67), (EN.Certificate.SharedKeys.v12077, maskMove68), (EN.Certificate.SharedKeys.v12196, maskMove69), (EN.Certificate.SharedKeys.v09973, maskMove70), (EN.Certificate.SharedKeys.v12727, maskMove71), (EN.Certificate.SharedKeys.v11064, maskMove72), (EN.Certificate.SharedKeys.v13457, maskMove73), (EN.Certificate.SharedKeys.v13582, maskMove74), (EN.Certificate.SharedKeys.v13785, maskMove75), (EN.Certificate.SharedKeys.v14022, maskMove76), (EN.Certificate.SharedKeys.v14298, maskMove77)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-397147) 33554432, #[(⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02200, maskMove61), (EN.Certificate.SharedKeys.v04618, maskMove78), (EN.Certificate.SharedKeys.v06569, maskMove63), (EN.Certificate.SharedKeys.v06582, maskMove79), (EN.Certificate.SharedKeys.v09026, maskMove65), (EN.Certificate.SharedKeys.v06751, maskMove80), (EN.Certificate.SharedKeys.v09282, maskMove67), (EN.Certificate.SharedKeys.v09294, maskMove81), (EN.Certificate.SharedKeys.v12196, maskMove69), (EN.Certificate.SharedKeys.v12369, maskMove82), (EN.Certificate.SharedKeys.v12727, maskMove71), (EN.Certificate.SharedKeys.v12731, maskMove83), (EN.Certificate.SharedKeys.v13457, maskMove73), (EN.Certificate.SharedKeys.v12950, maskMove84), (EN.Certificate.SharedKeys.v13785, maskMove75), (EN.Certificate.SharedKeys.v13797, maskMove85), (EN.Certificate.SharedKeys.v14298, maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2771079) 67108864, #[(⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02194, maskMove61), (EN.Certificate.SharedKeys.v05399, maskMove86), (EN.Certificate.SharedKeys.v06582, maskMove79), (EN.Certificate.SharedKeys.v07558, maskMove64), (EN.Certificate.SharedKeys.v09026, maskMove65), (EN.Certificate.SharedKeys.v08792, maskMove87), (EN.Certificate.SharedKeys.v09294, maskMove81), (EN.Certificate.SharedKeys.v12077, maskMove68), (EN.Certificate.SharedKeys.v12196, maskMove69), (EN.Certificate.SharedKeys.v10021, maskMove88), (EN.Certificate.SharedKeys.v12731, maskMove83), (EN.Certificate.SharedKeys.v11064, maskMove72), (EN.Certificate.SharedKeys.v13457, maskMove73), (EN.Certificate.SharedKeys.v13594, maskMove89), (EN.Certificate.SharedKeys.v13797, maskMove85), (EN.Certificate.SharedKeys.v14022, maskMove76), (EN.Certificate.SharedKeys.v14298, maskMove77)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3363415) 33554432, #[(⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02193, maskMove61), (EN.Certificate.SharedKeys.v05854, maskMove90), (EN.Certificate.SharedKeys.v06751, maskMove80), (EN.Certificate.SharedKeys.v08773, maskMove66), (EN.Certificate.SharedKeys.v09282, maskMove67), (EN.Certificate.SharedKeys.v08792, maskMove87), (EN.Certificate.SharedKeys.v09294, maskMove81), (EN.Certificate.SharedKeys.v12077, maskMove68), (EN.Certificate.SharedKeys.v12196, maskMove69), (EN.Certificate.SharedKeys.v12769, maskMove91), (EN.Certificate.SharedKeys.v12950, maskMove84), (EN.Certificate.SharedKeys.v13582, maskMove74), (EN.Certificate.SharedKeys.v13785, maskMove75), (EN.Certificate.SharedKeys.v13594, maskMove89), (EN.Certificate.SharedKeys.v13797, maskMove85), (EN.Certificate.SharedKeys.v14022, maskMove76), (EN.Certificate.SharedKeys.v14298, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-473815) 16777216, #[(⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02192, maskMove61), (EN.Certificate.SharedKeys.v08568, maskMove92), (EN.Certificate.SharedKeys.v12369, maskMove82), (EN.Certificate.SharedKeys.v09973, maskMove70), (EN.Certificate.SharedKeys.v12727, maskMove71), (EN.Certificate.SharedKeys.v10021, maskMove88), (EN.Certificate.SharedKeys.v12731, maskMove83), (EN.Certificate.SharedKeys.v11064, maskMove72), (EN.Certificate.SharedKeys.v13457, maskMove73), (EN.Certificate.SharedKeys.v12769, maskMove91), (EN.Certificate.SharedKeys.v12950, maskMove84), (EN.Certificate.SharedKeys.v13582, maskMove74), (EN.Certificate.SharedKeys.v13785, maskMove75), (EN.Certificate.SharedKeys.v13594, maskMove89), (EN.Certificate.SharedKeys.v13797, maskMove85), (EN.Certificate.SharedKeys.v14022, maskMove76), (EN.Certificate.SharedKeys.v14298, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2337893) 67108864, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05331, maskMove0), (EN.Certificate.SharedKeys.v16320, maskMove93), (EN.Certificate.SharedKeys.v16991, maskMove94), (EN.Certificate.SharedKeys.v17099, maskMove2), (EN.Certificate.SharedKeys.v18588, maskMove4), (EN.Certificate.SharedKeys.v18169, maskMove34), (EN.Certificate.SharedKeys.v18897, maskMove36), (EN.Certificate.SharedKeys.v22008, maskMove6), (EN.Certificate.SharedKeys.v22633, maskMove8), (EN.Certificate.SharedKeys.v18326, maskMove50), (EN.Certificate.SharedKeys.v22303, maskMove52), (EN.Certificate.SharedKeys.v19245, maskMove10), (EN.Certificate.SharedKeys.v22866, maskMove12), (EN.Certificate.SharedKeys.v25709, maskMove38), (EN.Certificate.SharedKeys.v25936, maskMove40), (EN.Certificate.SharedKeys.v26253, maskMove14), (EN.Certificate.SharedKeys.v26945, maskMove16), (EN.Certificate.SharedKeys.v24193, maskMove58), (EN.Certificate.SharedKeys.v24254, maskMove95), (EN.Certificate.SharedKeys.v24839, maskMove18), (EN.Certificate.SharedKeys.v26478, maskMove96), (EN.Certificate.SharedKeys.v26563, maskMove42), (EN.Certificate.SharedKeys.v26684, maskMove44), (EN.Certificate.SharedKeys.v28226, maskMove22), (EN.Certificate.SharedKeys.v28990, maskMove24), (EN.Certificate.SharedKeys.v27588, maskMove54), (EN.Certificate.SharedKeys.v28404, maskMove56), (EN.Certificate.SharedKeys.v27905, maskMove26), (EN.Certificate.SharedKeys.v29072, maskMove28), (EN.Certificate.SharedKeys.v29191, maskMove46), (EN.Certificate.SharedKeys.v29335, maskMove48), (EN.Certificate.SharedKeys.v29479, maskMove30), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (240543) 16777216, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05330, maskMove0), (EN.Certificate.SharedKeys.v16453, maskMove97), (EN.Certificate.SharedKeys.v16991, maskMove94), (EN.Certificate.SharedKeys.v18422, maskMove98), (EN.Certificate.SharedKeys.v18588, maskMove4), (EN.Certificate.SharedKeys.v18492, maskMove35), (EN.Certificate.SharedKeys.v18897, maskMove36), (EN.Certificate.SharedKeys.v22565, maskMove99), (EN.Certificate.SharedKeys.v22633, maskMove8), (EN.Certificate.SharedKeys.v22127, maskMove51), (EN.Certificate.SharedKeys.v22303, maskMove52), (EN.Certificate.SharedKeys.v22779, maskMove11), (EN.Certificate.SharedKeys.v22866, maskMove12), (EN.Certificate.SharedKeys.v25880, maskMove39), (EN.Certificate.SharedKeys.v25936, maskMove40), (EN.Certificate.SharedKeys.v26867, maskMove15), (EN.Certificate.SharedKeys.v26945, maskMove16), (EN.Certificate.SharedKeys.v22254, maskMove59), (EN.Certificate.SharedKeys.v24254, maskMove95), (EN.Certificate.SharedKeys.v25813, maskMove19), (EN.Certificate.SharedKeys.v26478, maskMove96), (EN.Certificate.SharedKeys.v26134, maskMove43), (EN.Certificate.SharedKeys.v26684, maskMove44), (EN.Certificate.SharedKeys.v28944, maskMove23), (EN.Certificate.SharedKeys.v28990, maskMove24), (EN.Certificate.SharedKeys.v28338, maskMove55), (EN.Certificate.SharedKeys.v28404, maskMove56), (EN.Certificate.SharedKeys.v29029, maskMove27), (EN.Certificate.SharedKeys.v29072, maskMove28), (EN.Certificate.SharedKeys.v29257, maskMove47), (EN.Certificate.SharedKeys.v29335, maskMove48), (EN.Certificate.SharedKeys.v29557, maskMove31), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-349099) 67108864, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05329, maskMove0), (EN.Certificate.SharedKeys.v16891, maskMove100), (EN.Certificate.SharedKeys.v17099, maskMove2), (EN.Certificate.SharedKeys.v18422, maskMove98), (EN.Certificate.SharedKeys.v18588, maskMove4), (EN.Certificate.SharedKeys.v21878, maskMove5), (EN.Certificate.SharedKeys.v22008, maskMove6), (EN.Certificate.SharedKeys.v22565, maskMove99), (EN.Certificate.SharedKeys.v22633, maskMove8), (EN.Certificate.SharedKeys.v19075, maskMove9), (EN.Certificate.SharedKeys.v19245, maskMove10), (EN.Certificate.SharedKeys.v22779, maskMove11), (EN.Certificate.SharedKeys.v22866, maskMove12), (EN.Certificate.SharedKeys.v26187, maskMove13), (EN.Certificate.SharedKeys.v26253, maskMove14), (EN.Certificate.SharedKeys.v26867, maskMove15), (EN.Certificate.SharedKeys.v26945, maskMove16), (EN.Certificate.SharedKeys.v24670, maskMove101), (EN.Certificate.SharedKeys.v24839, maskMove18), (EN.Certificate.SharedKeys.v25813, maskMove19), (EN.Certificate.SharedKeys.v26478, maskMove96), (EN.Certificate.SharedKeys.v28160, maskMove21), (EN.Certificate.SharedKeys.v28226, maskMove22), (EN.Certificate.SharedKeys.v28944, maskMove23), (EN.Certificate.SharedKeys.v28990, maskMove24), (EN.Certificate.SharedKeys.v27839, maskMove25), (EN.Certificate.SharedKeys.v27905, maskMove26), (EN.Certificate.SharedKeys.v29029, maskMove27), (EN.Certificate.SharedKeys.v29072, maskMove28), (EN.Certificate.SharedKeys.v29401, maskMove29), (EN.Certificate.SharedKeys.v29479, maskMove30), (EN.Certificate.SharedKeys.v29557, maskMove31), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-39369) 8388608, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05328, maskMove0), (EN.Certificate.SharedKeys.v17949, maskMove33), (EN.Certificate.SharedKeys.v18169, maskMove34), (EN.Certificate.SharedKeys.v18492, maskMove35), (EN.Certificate.SharedKeys.v18897, maskMove36), (EN.Certificate.SharedKeys.v21878, maskMove5), (EN.Certificate.SharedKeys.v22008, maskMove6), (EN.Certificate.SharedKeys.v22565, maskMove99), (EN.Certificate.SharedKeys.v22633, maskMove8), (EN.Certificate.SharedKeys.v25674, maskMove37), (EN.Certificate.SharedKeys.v25709, maskMove38), (EN.Certificate.SharedKeys.v25880, maskMove39), (EN.Certificate.SharedKeys.v25936, maskMove40), (EN.Certificate.SharedKeys.v26187, maskMove13), (EN.Certificate.SharedKeys.v26253, maskMove14), (EN.Certificate.SharedKeys.v26867, maskMove15), (EN.Certificate.SharedKeys.v26945, maskMove16), (EN.Certificate.SharedKeys.v26000, maskMove41), (EN.Certificate.SharedKeys.v26563, maskMove42), (EN.Certificate.SharedKeys.v26134, maskMove43), (EN.Certificate.SharedKeys.v26684, maskMove44), (EN.Certificate.SharedKeys.v28160, maskMove21), (EN.Certificate.SharedKeys.v28226, maskMove22), (EN.Certificate.SharedKeys.v28944, maskMove23), (EN.Certificate.SharedKeys.v28990, maskMove24), (EN.Certificate.SharedKeys.v29125, maskMove45), (EN.Certificate.SharedKeys.v29191, maskMove46), (EN.Certificate.SharedKeys.v29257, maskMove47), (EN.Certificate.SharedKeys.v29335, maskMove48), (EN.Certificate.SharedKeys.v29401, maskMove29), (EN.Certificate.SharedKeys.v29479, maskMove30), (EN.Certificate.SharedKeys.v29557, maskMove31), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-883321) 33554432, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05327, maskMove0), (EN.Certificate.SharedKeys.v18136, maskMove49), (EN.Certificate.SharedKeys.v18326, maskMove50), (EN.Certificate.SharedKeys.v22127, maskMove51), (EN.Certificate.SharedKeys.v22303, maskMove52), (EN.Certificate.SharedKeys.v19075, maskMove9), (EN.Certificate.SharedKeys.v19245, maskMove10), (EN.Certificate.SharedKeys.v22779, maskMove11), (EN.Certificate.SharedKeys.v22866, maskMove12), (EN.Certificate.SharedKeys.v25674, maskMove37), (EN.Certificate.SharedKeys.v25709, maskMove38), (EN.Certificate.SharedKeys.v25880, maskMove39), (EN.Certificate.SharedKeys.v25936, maskMove40), (EN.Certificate.SharedKeys.v26187, maskMove13), (EN.Certificate.SharedKeys.v26253, maskMove14), (EN.Certificate.SharedKeys.v26867, maskMove15), (EN.Certificate.SharedKeys.v26945, maskMove16), (EN.Certificate.SharedKeys.v27533, maskMove53), (EN.Certificate.SharedKeys.v27588, maskMove54), (EN.Certificate.SharedKeys.v28338, maskMove55), (EN.Certificate.SharedKeys.v28404, maskMove56), (EN.Certificate.SharedKeys.v27839, maskMove25), (EN.Certificate.SharedKeys.v27905, maskMove26), (EN.Certificate.SharedKeys.v29029, maskMove27), (EN.Certificate.SharedKeys.v29072, maskMove28), (EN.Certificate.SharedKeys.v29125, maskMove45), (EN.Certificate.SharedKeys.v29191, maskMove46), (EN.Certificate.SharedKeys.v29257, maskMove47), (EN.Certificate.SharedKeys.v29335, maskMove48), (EN.Certificate.SharedKeys.v29401, maskMove29), (EN.Certificate.SharedKeys.v29479, maskMove30), (EN.Certificate.SharedKeys.v29557, maskMove31), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (368143) 33554432, #[(⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05326, maskMove0), (EN.Certificate.SharedKeys.v21841, maskMove57), (EN.Certificate.SharedKeys.v24193, maskMove58), (EN.Certificate.SharedKeys.v22254, maskMove59), (EN.Certificate.SharedKeys.v24254, maskMove95), (EN.Certificate.SharedKeys.v24670, maskMove101), (EN.Certificate.SharedKeys.v24839, maskMove18), (EN.Certificate.SharedKeys.v25813, maskMove19), (EN.Certificate.SharedKeys.v26478, maskMove96), (EN.Certificate.SharedKeys.v26000, maskMove41), (EN.Certificate.SharedKeys.v26563, maskMove42), (EN.Certificate.SharedKeys.v26134, maskMove43), (EN.Certificate.SharedKeys.v26684, maskMove44), (EN.Certificate.SharedKeys.v28160, maskMove21), (EN.Certificate.SharedKeys.v28226, maskMove22), (EN.Certificate.SharedKeys.v28944, maskMove23), (EN.Certificate.SharedKeys.v28990, maskMove24), (EN.Certificate.SharedKeys.v27533, maskMove53), (EN.Certificate.SharedKeys.v27588, maskMove54), (EN.Certificate.SharedKeys.v28338, maskMove55), (EN.Certificate.SharedKeys.v28404, maskMove56), (EN.Certificate.SharedKeys.v27839, maskMove25), (EN.Certificate.SharedKeys.v27905, maskMove26), (EN.Certificate.SharedKeys.v29029, maskMove27), (EN.Certificate.SharedKeys.v29072, maskMove28), (EN.Certificate.SharedKeys.v29125, maskMove45), (EN.Certificate.SharedKeys.v29191, maskMove46), (EN.Certificate.SharedKeys.v29257, maskMove47), (EN.Certificate.SharedKeys.v29335, maskMove48), (EN.Certificate.SharedKeys.v29401, maskMove29), (EN.Certificate.SharedKeys.v29479, maskMove30), (EN.Certificate.SharedKeys.v29557, maskMove31), (EN.Certificate.SharedKeys.v29648, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-687149) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00651, maskMove102), (EN.Certificate.SharedKeys.v01595, maskMove103), (EN.Certificate.SharedKeys.v01815, maskMove104), (EN.Certificate.SharedKeys.v02878, maskMove105), (EN.Certificate.SharedKeys.v03404, maskMove106), (EN.Certificate.SharedKeys.v03019, maskMove107), (EN.Certificate.SharedKeys.v03489, maskMove108), (EN.Certificate.SharedKeys.v03579, maskMove109), (EN.Certificate.SharedKeys.v03741, maskMove110)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-138913) 8388608, #[(⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 5, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00646, maskMove0), (EN.Certificate.SharedKeys.v02274, maskMove1), (EN.Certificate.SharedKeys.v03013, maskMove2), (EN.Certificate.SharedKeys.v03019, maskMove3), (EN.Certificate.SharedKeys.v03489, maskMove4), (EN.Certificate.SharedKeys.v03119, maskMove5), (EN.Certificate.SharedKeys.v03569, maskMove6), (EN.Certificate.SharedKeys.v03579, maskMove7), (EN.Certificate.SharedKeys.v03741, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2095775) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00655, maskMove0), (EN.Certificate.SharedKeys.v01590, maskMove9), (EN.Certificate.SharedKeys.v01815, maskMove10), (EN.Certificate.SharedKeys.v02869, maskMove11), (EN.Certificate.SharedKeys.v03404, maskMove12), (EN.Certificate.SharedKeys.v03013, maskMove2), (EN.Certificate.SharedKeys.v03489, maskMove4), (EN.Certificate.SharedKeys.v03569, maskMove6), (EN.Certificate.SharedKeys.v03741, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1470013) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00648, maskMove0), (EN.Certificate.SharedKeys.v02057, maskMove13), (EN.Certificate.SharedKeys.v02869, maskMove11), (EN.Certificate.SharedKeys.v02878, maskMove14), (EN.Certificate.SharedKeys.v03404, maskMove12), (EN.Certificate.SharedKeys.v03119, maskMove5), (EN.Certificate.SharedKeys.v03569, maskMove6), (EN.Certificate.SharedKeys.v03579, maskMove7), (EN.Certificate.SharedKeys.v03741, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-431273) 16777216, #[(⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02269, maskMove15), (EN.Certificate.SharedKeys.v05338, maskMove16), (EN.Certificate.SharedKeys.v06632, maskMove17), (EN.Certificate.SharedKeys.v07546, maskMove18), (EN.Certificate.SharedKeys.v09086, maskMove19), (EN.Certificate.SharedKeys.v08829, maskMove20), (EN.Certificate.SharedKeys.v09316, maskMove21), (EN.Certificate.SharedKeys.v12118, maskMove22), (EN.Certificate.SharedKeys.v12233, maskMove23), (EN.Certificate.SharedKeys.v09966, maskMove24), (EN.Certificate.SharedKeys.v12723, maskMove25), (EN.Certificate.SharedKeys.v11057, maskMove26), (EN.Certificate.SharedKeys.v13453, maskMove27), (EN.Certificate.SharedKeys.v13615, maskMove28), (EN.Certificate.SharedKeys.v13818, maskMove29), (EN.Certificate.SharedKeys.v14048, maskMove30), (EN.Certificate.SharedKeys.v14324, maskMove31)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-47665) 1048576, #[(⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02274, maskMove15), (EN.Certificate.SharedKeys.v04640, maskMove32), (EN.Certificate.SharedKeys.v06631, maskMove33), (EN.Certificate.SharedKeys.v06632, maskMove17), (EN.Certificate.SharedKeys.v09086, maskMove19), (EN.Certificate.SharedKeys.v06776, maskMove34), (EN.Certificate.SharedKeys.v09314, maskMove35), (EN.Certificate.SharedKeys.v09316, maskMove21), (EN.Certificate.SharedKeys.v12233, maskMove23), (EN.Certificate.SharedKeys.v12443, maskMove36), (EN.Certificate.SharedKeys.v12722, maskMove37), (EN.Certificate.SharedKeys.v12723, maskMove25), (EN.Certificate.SharedKeys.v13453, maskMove27), (EN.Certificate.SharedKeys.v13013, maskMove38), (EN.Certificate.SharedKeys.v13816, maskMove39), (EN.Certificate.SharedKeys.v13818, maskMove29), (EN.Certificate.SharedKeys.v14324, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-780161) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02270, maskMove15), (EN.Certificate.SharedKeys.v05336, maskMove40), (EN.Certificate.SharedKeys.v06631, maskMove33), (EN.Certificate.SharedKeys.v07546, maskMove18), (EN.Certificate.SharedKeys.v09086, maskMove19), (EN.Certificate.SharedKeys.v08827, maskMove41), (EN.Certificate.SharedKeys.v09314, maskMove35), (EN.Certificate.SharedKeys.v12118, maskMove22), (EN.Certificate.SharedKeys.v12233, maskMove23), (EN.Certificate.SharedKeys.v09965, maskMove42), (EN.Certificate.SharedKeys.v12722, maskMove37), (EN.Certificate.SharedKeys.v11057, maskMove26), (EN.Certificate.SharedKeys.v13453, maskMove27), (EN.Certificate.SharedKeys.v13613, maskMove43), (EN.Certificate.SharedKeys.v13816, maskMove39), (EN.Certificate.SharedKeys.v14048, maskMove30), (EN.Certificate.SharedKeys.v14324, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-385493) 16777216, #[(⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02268, maskMove15), (EN.Certificate.SharedKeys.v05831, maskMove44), (EN.Certificate.SharedKeys.v06776, maskMove34), (EN.Certificate.SharedKeys.v08827, maskMove41), (EN.Certificate.SharedKeys.v09314, maskMove35), (EN.Certificate.SharedKeys.v08829, maskMove20), (EN.Certificate.SharedKeys.v09316, maskMove21), (EN.Certificate.SharedKeys.v12118, maskMove22), (EN.Certificate.SharedKeys.v12233, maskMove23), (EN.Certificate.SharedKeys.v12755, maskMove45), (EN.Certificate.SharedKeys.v13013, maskMove38), (EN.Certificate.SharedKeys.v13613, maskMove43), (EN.Certificate.SharedKeys.v13816, maskMove39), (EN.Certificate.SharedKeys.v13615, maskMove28), (EN.Certificate.SharedKeys.v13818, maskMove29), (EN.Certificate.SharedKeys.v14048, maskMove30), (EN.Certificate.SharedKeys.v14324, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-617735) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02267, maskMove15), (EN.Certificate.SharedKeys.v08654, maskMove46), (EN.Certificate.SharedKeys.v12443, maskMove36), (EN.Certificate.SharedKeys.v09965, maskMove42), (EN.Certificate.SharedKeys.v12722, maskMove37), (EN.Certificate.SharedKeys.v09966, maskMove24), (EN.Certificate.SharedKeys.v12723, maskMove25), (EN.Certificate.SharedKeys.v11057, maskMove26), (EN.Certificate.SharedKeys.v13453, maskMove27), (EN.Certificate.SharedKeys.v12755, maskMove45), (EN.Certificate.SharedKeys.v13013, maskMove38), (EN.Certificate.SharedKeys.v13613, maskMove43), (EN.Certificate.SharedKeys.v13816, maskMove39), (EN.Certificate.SharedKeys.v13615, maskMove28), (EN.Certificate.SharedKeys.v13818, maskMove29), (EN.Certificate.SharedKeys.v14048, maskMove30), (EN.Certificate.SharedKeys.v14324, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-118445) 8388608, #[(⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01595, maskMove9), (EN.Certificate.SharedKeys.v04170, maskMove47), (EN.Certificate.SharedKeys.v04414, maskMove48), (EN.Certificate.SharedKeys.v05722, maskMove49), (EN.Certificate.SharedKeys.v06884, maskMove50), (EN.Certificate.SharedKeys.v05778, maskMove51), (EN.Certificate.SharedKeys.v06932, maskMove52), (EN.Certificate.SharedKeys.v08504, maskMove53), (EN.Certificate.SharedKeys.v09427, maskMove54), (EN.Certificate.SharedKeys.v07368, maskMove55), (EN.Certificate.SharedKeys.v08002, maskMove56), (EN.Certificate.SharedKeys.v10125, maskMove57), (EN.Certificate.SharedKeys.v10812, maskMove58), (EN.Certificate.SharedKeys.v10174, maskMove59), (EN.Certificate.SharedKeys.v10868, maskMove60), (EN.Certificate.SharedKeys.v11383, maskMove61), (EN.Certificate.SharedKeys.v11720, maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1115247) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01583, maskMove9), (EN.Certificate.SharedKeys.v05337, maskMove63), (EN.Certificate.SharedKeys.v05778, maskMove51), (EN.Certificate.SharedKeys.v06540, maskMove64), (EN.Certificate.SharedKeys.v06932, maskMove52), (EN.Certificate.SharedKeys.v08368, maskMove65), (EN.Certificate.SharedKeys.v08504, maskMove53), (EN.Certificate.SharedKeys.v09246, maskMove66), (EN.Certificate.SharedKeys.v09427, maskMove54), (EN.Certificate.SharedKeys.v09963, maskMove67), (EN.Certificate.SharedKeys.v10174, maskMove59), (EN.Certificate.SharedKeys.v10603, maskMove68), (EN.Certificate.SharedKeys.v10868, maskMove60), (EN.Certificate.SharedKeys.v11158, maskMove69), (EN.Certificate.SharedKeys.v11383, maskMove61), (EN.Certificate.SharedKeys.v11565, maskMove70), (EN.Certificate.SharedKeys.v11720, maskMove62)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-231875) 8388608, #[(⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01590, maskMove9), (EN.Certificate.SharedKeys.v04294, maskMove71), (EN.Certificate.SharedKeys.v04414, maskMove48), (EN.Certificate.SharedKeys.v06482, maskMove72), (EN.Certificate.SharedKeys.v06884, maskMove50), (EN.Certificate.SharedKeys.v06540, maskMove64), (EN.Certificate.SharedKeys.v06932, maskMove52), (EN.Certificate.SharedKeys.v09246, maskMove66), (EN.Certificate.SharedKeys.v09427, maskMove54), (EN.Certificate.SharedKeys.v07692, maskMove73), (EN.Certificate.SharedKeys.v08002, maskMove56), (EN.Certificate.SharedKeys.v10503, maskMove74), (EN.Certificate.SharedKeys.v10812, maskMove58), (EN.Certificate.SharedKeys.v10603, maskMove68), (EN.Certificate.SharedKeys.v10868, maskMove60), (EN.Certificate.SharedKeys.v11565, maskMove70), (EN.Certificate.SharedKeys.v11720, maskMove62)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-279415) 8388608, #[(⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01586, maskMove9), (EN.Certificate.SharedKeys.v05244, maskMove75), (EN.Certificate.SharedKeys.v05722, maskMove49), (EN.Certificate.SharedKeys.v06482, maskMove72), (EN.Certificate.SharedKeys.v06884, maskMove50), (EN.Certificate.SharedKeys.v08368, maskMove65), (EN.Certificate.SharedKeys.v08504, maskMove53), (EN.Certificate.SharedKeys.v09246, maskMove66), (EN.Certificate.SharedKeys.v09427, maskMove54), (EN.Certificate.SharedKeys.v09877, maskMove76), (EN.Certificate.SharedKeys.v10125, maskMove57), (EN.Certificate.SharedKeys.v10503, maskMove74), (EN.Certificate.SharedKeys.v10812, maskMove58), (EN.Certificate.SharedKeys.v11158, maskMove69), (EN.Certificate.SharedKeys.v11383, maskMove61), (EN.Certificate.SharedKeys.v11565, maskMove70), (EN.Certificate.SharedKeys.v11720, maskMove62)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-114311) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01582, maskMove9), (EN.Certificate.SharedKeys.v07169, maskMove77), (EN.Certificate.SharedKeys.v07368, maskMove55), (EN.Certificate.SharedKeys.v07692, maskMove73), (EN.Certificate.SharedKeys.v08002, maskMove56), (EN.Certificate.SharedKeys.v09877, maskMove76), (EN.Certificate.SharedKeys.v10125, maskMove57), (EN.Certificate.SharedKeys.v10503, maskMove74), (EN.Certificate.SharedKeys.v10812, maskMove58), (EN.Certificate.SharedKeys.v09963, maskMove67), (EN.Certificate.SharedKeys.v10174, maskMove59), (EN.Certificate.SharedKeys.v10603, maskMove68), (EN.Certificate.SharedKeys.v10868, maskMove60), (EN.Certificate.SharedKeys.v11158, maskMove69), (EN.Certificate.SharedKeys.v11383, maskMove61), (EN.Certificate.SharedKeys.v11565, maskMove70), (EN.Certificate.SharedKeys.v11720, maskMove62)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (875283) 67108864, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05338, maskMove78), (EN.Certificate.SharedKeys.v16321, maskMove79), (EN.Certificate.SharedKeys.v16992, maskMove80), (EN.Certificate.SharedKeys.v17097, maskMove81), (EN.Certificate.SharedKeys.v18590, maskMove82), (EN.Certificate.SharedKeys.v18170, maskMove83), (EN.Certificate.SharedKeys.v18898, maskMove84), (EN.Certificate.SharedKeys.v22009, maskMove85), (EN.Certificate.SharedKeys.v22635, maskMove86), (EN.Certificate.SharedKeys.v18325, maskMove87), (EN.Certificate.SharedKeys.v22301, maskMove88), (EN.Certificate.SharedKeys.v19244, maskMove89), (EN.Certificate.SharedKeys.v22864, maskMove90), (EN.Certificate.SharedKeys.v25712, maskMove91), (EN.Certificate.SharedKeys.v25939, maskMove92), (EN.Certificate.SharedKeys.v26252, maskMove93), (EN.Certificate.SharedKeys.v26946, maskMove94), (EN.Certificate.SharedKeys.v24207, maskMove95), (EN.Certificate.SharedKeys.v24265, maskMove96), (EN.Certificate.SharedKeys.v24838, maskMove97), (EN.Certificate.SharedKeys.v26492, maskMove98), (EN.Certificate.SharedKeys.v26581, maskMove99), (EN.Certificate.SharedKeys.v26702, maskMove100), (EN.Certificate.SharedKeys.v28227, maskMove101), (EN.Certificate.SharedKeys.v28991, maskMove102), (EN.Certificate.SharedKeys.v27587, maskMove103), (EN.Certificate.SharedKeys.v28403, maskMove104), (EN.Certificate.SharedKeys.v27904, maskMove105), (EN.Certificate.SharedKeys.v29071, maskMove106), (EN.Certificate.SharedKeys.v29192, maskMove107), (EN.Certificate.SharedKeys.v29336, maskMove108), (EN.Certificate.SharedKeys.v29480, maskMove109), (EN.Certificate.SharedKeys.v29649, maskMove110)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (260867) 67108864, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05337, maskMove78), (EN.Certificate.SharedKeys.v16462, maskMove111), (EN.Certificate.SharedKeys.v16992, maskMove80), (EN.Certificate.SharedKeys.v18424, maskMove112), (EN.Certificate.SharedKeys.v18590, maskMove82), (EN.Certificate.SharedKeys.v18500, maskMove113), (EN.Certificate.SharedKeys.v18898, maskMove84), (EN.Certificate.SharedKeys.v22567, maskMove114), (EN.Certificate.SharedKeys.v22635, maskMove86), (EN.Certificate.SharedKeys.v22126, maskMove115), (EN.Certificate.SharedKeys.v22301, maskMove88), (EN.Certificate.SharedKeys.v22777, maskMove116), (EN.Certificate.SharedKeys.v22864, maskMove90), (EN.Certificate.SharedKeys.v25883, maskMove117), (EN.Certificate.SharedKeys.v25939, maskMove92), (EN.Certificate.SharedKeys.v26868, maskMove118), (EN.Certificate.SharedKeys.v26946, maskMove94), (EN.Certificate.SharedKeys.v22269, maskMove119), (EN.Certificate.SharedKeys.v24265, maskMove96), (EN.Certificate.SharedKeys.v25830, maskMove120), (EN.Certificate.SharedKeys.v26492, maskMove98), (EN.Certificate.SharedKeys.v26144, maskMove121), (EN.Certificate.SharedKeys.v26702, maskMove100), (EN.Certificate.SharedKeys.v28945, maskMove122), (EN.Certificate.SharedKeys.v28991, maskMove102), (EN.Certificate.SharedKeys.v28337, maskMove123), (EN.Certificate.SharedKeys.v28403, maskMove104), (EN.Certificate.SharedKeys.v29028, maskMove124), (EN.Certificate.SharedKeys.v29071, maskMove106), (EN.Certificate.SharedKeys.v29258, maskMove125), (EN.Certificate.SharedKeys.v29336, maskMove108), (EN.Certificate.SharedKeys.v29558, maskMove126), (EN.Certificate.SharedKeys.v29649, maskMove110)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-558423) 33554432, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05336, maskMove78), (EN.Certificate.SharedKeys.v16889, maskMove127), (EN.Certificate.SharedKeys.v17097, maskMove81), (EN.Certificate.SharedKeys.v18424, maskMove112), (EN.Certificate.SharedKeys.v18590, maskMove82), (EN.Certificate.SharedKeys.v21879, maskMove128), (EN.Certificate.SharedKeys.v22009, maskMove85), (EN.Certificate.SharedKeys.v22567, maskMove114), (EN.Certificate.SharedKeys.v22635, maskMove86), (EN.Certificate.SharedKeys.v19074, maskMove129), (EN.Certificate.SharedKeys.v19244, maskMove89), (EN.Certificate.SharedKeys.v22777, maskMove116), (EN.Certificate.SharedKeys.v22864, maskMove90), (EN.Certificate.SharedKeys.v26186, maskMove130), (EN.Certificate.SharedKeys.v26252, maskMove93), (EN.Certificate.SharedKeys.v26868, maskMove118), (EN.Certificate.SharedKeys.v26946, maskMove94), (EN.Certificate.SharedKeys.v24669, maskMove131), (EN.Certificate.SharedKeys.v24838, maskMove97), (EN.Certificate.SharedKeys.v25830, maskMove120), (EN.Certificate.SharedKeys.v26492, maskMove98), (EN.Certificate.SharedKeys.v28161, maskMove132), (EN.Certificate.SharedKeys.v28227, maskMove101), (EN.Certificate.SharedKeys.v28945, maskMove122), (EN.Certificate.SharedKeys.v28991, maskMove102), (EN.Certificate.SharedKeys.v27838, maskMove133), (EN.Certificate.SharedKeys.v27904, maskMove105), (EN.Certificate.SharedKeys.v29028, maskMove124), (EN.Certificate.SharedKeys.v29071, maskMove106), (EN.Certificate.SharedKeys.v29402, maskMove134), (EN.Certificate.SharedKeys.v29480, maskMove109), (EN.Certificate.SharedKeys.v29558, maskMove126), (EN.Certificate.SharedKeys.v29649, maskMove110)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05536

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
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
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
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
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
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-340101) 33554432, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05335, maskMove0), (EN.Certificate.SharedKeys.v17946, maskMove1), (EN.Certificate.SharedKeys.v18170, maskMove2), (EN.Certificate.SharedKeys.v18500, maskMove3), (EN.Certificate.SharedKeys.v18898, maskMove4), (EN.Certificate.SharedKeys.v21879, maskMove5), (EN.Certificate.SharedKeys.v22009, maskMove6), (EN.Certificate.SharedKeys.v22567, maskMove7), (EN.Certificate.SharedKeys.v22635, maskMove8), (EN.Certificate.SharedKeys.v25672, maskMove9), (EN.Certificate.SharedKeys.v25712, maskMove10), (EN.Certificate.SharedKeys.v25883, maskMove11), (EN.Certificate.SharedKeys.v25939, maskMove12), (EN.Certificate.SharedKeys.v26186, maskMove13), (EN.Certificate.SharedKeys.v26252, maskMove14), (EN.Certificate.SharedKeys.v26868, maskMove15), (EN.Certificate.SharedKeys.v26946, maskMove16), (EN.Certificate.SharedKeys.v26010, maskMove17), (EN.Certificate.SharedKeys.v26581, maskMove18), (EN.Certificate.SharedKeys.v26144, maskMove19), (EN.Certificate.SharedKeys.v26702, maskMove20), (EN.Certificate.SharedKeys.v28161, maskMove21), (EN.Certificate.SharedKeys.v28227, maskMove22), (EN.Certificate.SharedKeys.v28945, maskMove23), (EN.Certificate.SharedKeys.v28991, maskMove24), (EN.Certificate.SharedKeys.v29126, maskMove25), (EN.Certificate.SharedKeys.v29192, maskMove26), (EN.Certificate.SharedKeys.v29258, maskMove27), (EN.Certificate.SharedKeys.v29336, maskMove28), (EN.Certificate.SharedKeys.v29402, maskMove29), (EN.Certificate.SharedKeys.v29480, maskMove30), (EN.Certificate.SharedKeys.v29558, maskMove31), (EN.Certificate.SharedKeys.v29649, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-140867) 16777216, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05334, maskMove0), (EN.Certificate.SharedKeys.v18139, maskMove33), (EN.Certificate.SharedKeys.v18325, maskMove34), (EN.Certificate.SharedKeys.v22126, maskMove35), (EN.Certificate.SharedKeys.v22301, maskMove36), (EN.Certificate.SharedKeys.v19074, maskMove37), (EN.Certificate.SharedKeys.v19244, maskMove38), (EN.Certificate.SharedKeys.v22777, maskMove39), (EN.Certificate.SharedKeys.v22864, maskMove40), (EN.Certificate.SharedKeys.v25672, maskMove9), (EN.Certificate.SharedKeys.v25712, maskMove10), (EN.Certificate.SharedKeys.v25883, maskMove11), (EN.Certificate.SharedKeys.v25939, maskMove12), (EN.Certificate.SharedKeys.v26186, maskMove13), (EN.Certificate.SharedKeys.v26252, maskMove14), (EN.Certificate.SharedKeys.v26868, maskMove15), (EN.Certificate.SharedKeys.v26946, maskMove16), (EN.Certificate.SharedKeys.v27532, maskMove41), (EN.Certificate.SharedKeys.v27587, maskMove42), (EN.Certificate.SharedKeys.v28337, maskMove43), (EN.Certificate.SharedKeys.v28403, maskMove44), (EN.Certificate.SharedKeys.v27838, maskMove45), (EN.Certificate.SharedKeys.v27904, maskMove46), (EN.Certificate.SharedKeys.v29028, maskMove47), (EN.Certificate.SharedKeys.v29071, maskMove48), (EN.Certificate.SharedKeys.v29126, maskMove25), (EN.Certificate.SharedKeys.v29192, maskMove26), (EN.Certificate.SharedKeys.v29258, maskMove27), (EN.Certificate.SharedKeys.v29336, maskMove28), (EN.Certificate.SharedKeys.v29402, maskMove29), (EN.Certificate.SharedKeys.v29480, maskMove30), (EN.Certificate.SharedKeys.v29558, maskMove31), (EN.Certificate.SharedKeys.v29649, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-936277) 67108864, #[(⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05333, maskMove0), (EN.Certificate.SharedKeys.v21856, maskMove49), (EN.Certificate.SharedKeys.v24207, maskMove50), (EN.Certificate.SharedKeys.v22269, maskMove51), (EN.Certificate.SharedKeys.v24265, maskMove52), (EN.Certificate.SharedKeys.v24669, maskMove53), (EN.Certificate.SharedKeys.v24838, maskMove54), (EN.Certificate.SharedKeys.v25830, maskMove55), (EN.Certificate.SharedKeys.v26492, maskMove56), (EN.Certificate.SharedKeys.v26010, maskMove17), (EN.Certificate.SharedKeys.v26581, maskMove18), (EN.Certificate.SharedKeys.v26144, maskMove19), (EN.Certificate.SharedKeys.v26702, maskMove20), (EN.Certificate.SharedKeys.v28161, maskMove21), (EN.Certificate.SharedKeys.v28227, maskMove22), (EN.Certificate.SharedKeys.v28945, maskMove23), (EN.Certificate.SharedKeys.v28991, maskMove24), (EN.Certificate.SharedKeys.v27532, maskMove41), (EN.Certificate.SharedKeys.v27587, maskMove42), (EN.Certificate.SharedKeys.v28337, maskMove43), (EN.Certificate.SharedKeys.v28403, maskMove44), (EN.Certificate.SharedKeys.v27838, maskMove45), (EN.Certificate.SharedKeys.v27904, maskMove46), (EN.Certificate.SharedKeys.v29028, maskMove47), (EN.Certificate.SharedKeys.v29071, maskMove48), (EN.Certificate.SharedKeys.v29126, maskMove25), (EN.Certificate.SharedKeys.v29192, maskMove26), (EN.Certificate.SharedKeys.v29258, maskMove27), (EN.Certificate.SharedKeys.v29336, maskMove28), (EN.Certificate.SharedKeys.v29402, maskMove29), (EN.Certificate.SharedKeys.v29480, maskMove30), (EN.Certificate.SharedKeys.v29558, maskMove31), (EN.Certificate.SharedKeys.v29649, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-454599) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01633, maskMove57), (EN.Certificate.SharedKeys.v04183, maskMove58), (EN.Certificate.SharedKeys.v04427, maskMove59), (EN.Certificate.SharedKeys.v05782, maskMove60), (EN.Certificate.SharedKeys.v06943, maskMove61), (EN.Certificate.SharedKeys.v05783, maskMove62), (EN.Certificate.SharedKeys.v06944, maskMove63), (EN.Certificate.SharedKeys.v08516, maskMove64), (EN.Certificate.SharedKeys.v09441, maskMove65), (EN.Certificate.SharedKeys.v07326, maskMove66), (EN.Certificate.SharedKeys.v07950, maskMove67), (EN.Certificate.SharedKeys.v10139, maskMove68), (EN.Certificate.SharedKeys.v10826, maskMove69), (EN.Certificate.SharedKeys.v10141, maskMove70), (EN.Certificate.SharedKeys.v10828, maskMove71), (EN.Certificate.SharedKeys.v11397, maskMove72), (EN.Certificate.SharedKeys.v11734, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-575831) 16777216, #[(⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01625, maskMove57), (EN.Certificate.SharedKeys.v05344, maskMove74), (EN.Certificate.SharedKeys.v05783, maskMove62), (EN.Certificate.SharedKeys.v06554, maskMove75), (EN.Certificate.SharedKeys.v06944, maskMove63), (EN.Certificate.SharedKeys.v08422, maskMove76), (EN.Certificate.SharedKeys.v08516, maskMove64), (EN.Certificate.SharedKeys.v09274, maskMove77), (EN.Certificate.SharedKeys.v09441, maskMove65), (EN.Certificate.SharedKeys.v09907, maskMove78), (EN.Certificate.SharedKeys.v10141, maskMove70), (EN.Certificate.SharedKeys.v10533, maskMove79), (EN.Certificate.SharedKeys.v10828, maskMove71), (EN.Certificate.SharedKeys.v11172, maskMove80), (EN.Certificate.SharedKeys.v11397, maskMove72), (EN.Certificate.SharedKeys.v11579, maskMove81), (EN.Certificate.SharedKeys.v11734, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-487823) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01629, maskMove57), (EN.Certificate.SharedKeys.v04311, maskMove82), (EN.Certificate.SharedKeys.v04427, maskMove59), (EN.Certificate.SharedKeys.v06552, maskMove83), (EN.Certificate.SharedKeys.v06943, maskMove61), (EN.Certificate.SharedKeys.v06554, maskMove75), (EN.Certificate.SharedKeys.v06944, maskMove63), (EN.Certificate.SharedKeys.v09274, maskMove77), (EN.Certificate.SharedKeys.v09441, maskMove65), (EN.Certificate.SharedKeys.v07649, maskMove84), (EN.Certificate.SharedKeys.v07950, maskMove67), (EN.Certificate.SharedKeys.v10531, maskMove85), (EN.Certificate.SharedKeys.v10826, maskMove69), (EN.Certificate.SharedKeys.v10533, maskMove79), (EN.Certificate.SharedKeys.v10828, maskMove71), (EN.Certificate.SharedKeys.v11579, maskMove81), (EN.Certificate.SharedKeys.v11734, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3973585) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01626, maskMove57), (EN.Certificate.SharedKeys.v05342, maskMove86), (EN.Certificate.SharedKeys.v05782, maskMove60), (EN.Certificate.SharedKeys.v06552, maskMove83), (EN.Certificate.SharedKeys.v06943, maskMove61), (EN.Certificate.SharedKeys.v08422, maskMove76), (EN.Certificate.SharedKeys.v08516, maskMove64), (EN.Certificate.SharedKeys.v09274, maskMove77), (EN.Certificate.SharedKeys.v09441, maskMove65), (EN.Certificate.SharedKeys.v09905, maskMove87), (EN.Certificate.SharedKeys.v10139, maskMove68), (EN.Certificate.SharedKeys.v10531, maskMove85), (EN.Certificate.SharedKeys.v10826, maskMove69), (EN.Certificate.SharedKeys.v11172, maskMove80), (EN.Certificate.SharedKeys.v11397, maskMove72), (EN.Certificate.SharedKeys.v11579, maskMove81), (EN.Certificate.SharedKeys.v11734, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4747) 2097152, #[(⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01624, maskMove57), (EN.Certificate.SharedKeys.v07130, maskMove88), (EN.Certificate.SharedKeys.v07326, maskMove66), (EN.Certificate.SharedKeys.v07649, maskMove84), (EN.Certificate.SharedKeys.v07950, maskMove67), (EN.Certificate.SharedKeys.v09905, maskMove87), (EN.Certificate.SharedKeys.v10139, maskMove68), (EN.Certificate.SharedKeys.v10531, maskMove85), (EN.Certificate.SharedKeys.v10826, maskMove69), (EN.Certificate.SharedKeys.v09907, maskMove78), (EN.Certificate.SharedKeys.v10141, maskMove70), (EN.Certificate.SharedKeys.v10533, maskMove79), (EN.Certificate.SharedKeys.v10828, maskMove71), (EN.Certificate.SharedKeys.v11172, maskMove80), (EN.Certificate.SharedKeys.v11397, maskMove72), (EN.Certificate.SharedKeys.v11579, maskMove81), (EN.Certificate.SharedKeys.v11734, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (948201) 67108864, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05345, maskMove0), (EN.Certificate.SharedKeys.v16322, maskMove89), (EN.Certificate.SharedKeys.v16999, maskMove90), (EN.Certificate.SharedKeys.v17100, maskMove91), (EN.Certificate.SharedKeys.v18591, maskMove92), (EN.Certificate.SharedKeys.v18185, maskMove2), (EN.Certificate.SharedKeys.v18907, maskMove4), (EN.Certificate.SharedKeys.v22012, maskMove6), (EN.Certificate.SharedKeys.v22636, maskMove8), (EN.Certificate.SharedKeys.v18328, maskMove34), (EN.Certificate.SharedKeys.v22305, maskMove36), (EN.Certificate.SharedKeys.v19246, maskMove38), (EN.Certificate.SharedKeys.v22867, maskMove40), (EN.Certificate.SharedKeys.v25713, maskMove10), (EN.Certificate.SharedKeys.v25940, maskMove12), (EN.Certificate.SharedKeys.v26254, maskMove14), (EN.Certificate.SharedKeys.v26947, maskMove16), (EN.Certificate.SharedKeys.v24201, maskMove50), (EN.Certificate.SharedKeys.v24262, maskMove93), (EN.Certificate.SharedKeys.v24828, maskMove54), (EN.Certificate.SharedKeys.v26488, maskMove94), (EN.Certificate.SharedKeys.v26587, maskMove18), (EN.Certificate.SharedKeys.v26708, maskMove20), (EN.Certificate.SharedKeys.v28228, maskMove22), (EN.Certificate.SharedKeys.v28992, maskMove24), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v28405, maskMove44), (EN.Certificate.SharedKeys.v27906, maskMove46), (EN.Certificate.SharedKeys.v29073, maskMove48), (EN.Certificate.SharedKeys.v29193, maskMove26), (EN.Certificate.SharedKeys.v29337, maskMove28), (EN.Certificate.SharedKeys.v29481, maskMove30), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2930897) 67108864, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05344, maskMove0), (EN.Certificate.SharedKeys.v16463, maskMove95), (EN.Certificate.SharedKeys.v16999, maskMove90), (EN.Certificate.SharedKeys.v18425, maskMove96), (EN.Certificate.SharedKeys.v18591, maskMove92), (EN.Certificate.SharedKeys.v18506, maskMove3), (EN.Certificate.SharedKeys.v18907, maskMove4), (EN.Certificate.SharedKeys.v22569, maskMove7), (EN.Certificate.SharedKeys.v22636, maskMove8), (EN.Certificate.SharedKeys.v22129, maskMove35), (EN.Certificate.SharedKeys.v22305, maskMove36), (EN.Certificate.SharedKeys.v22781, maskMove39), (EN.Certificate.SharedKeys.v22867, maskMove40), (EN.Certificate.SharedKeys.v25892, maskMove11), (EN.Certificate.SharedKeys.v25940, maskMove12), (EN.Certificate.SharedKeys.v26869, maskMove15), (EN.Certificate.SharedKeys.v26947, maskMove16), (EN.Certificate.SharedKeys.v22256, maskMove51), (EN.Certificate.SharedKeys.v24262, maskMove93), (EN.Certificate.SharedKeys.v25823, maskMove55), (EN.Certificate.SharedKeys.v26488, maskMove94), (EN.Certificate.SharedKeys.v26146, maskMove19), (EN.Certificate.SharedKeys.v26708, maskMove20), (EN.Certificate.SharedKeys.v28946, maskMove23), (EN.Certificate.SharedKeys.v28992, maskMove24), (EN.Certificate.SharedKeys.v28339, maskMove43), (EN.Certificate.SharedKeys.v28405, maskMove44), (EN.Certificate.SharedKeys.v29030, maskMove47), (EN.Certificate.SharedKeys.v29073, maskMove48), (EN.Certificate.SharedKeys.v29259, maskMove27), (EN.Certificate.SharedKeys.v29337, maskMove28), (EN.Certificate.SharedKeys.v29559, maskMove31), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (177835) 33554432, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05343, maskMove0), (EN.Certificate.SharedKeys.v16892, maskMove97), (EN.Certificate.SharedKeys.v17100, maskMove91), (EN.Certificate.SharedKeys.v18425, maskMove96), (EN.Certificate.SharedKeys.v18591, maskMove92), (EN.Certificate.SharedKeys.v21882, maskMove5), (EN.Certificate.SharedKeys.v22012, maskMove6), (EN.Certificate.SharedKeys.v22569, maskMove7), (EN.Certificate.SharedKeys.v22636, maskMove8), (EN.Certificate.SharedKeys.v19077, maskMove37), (EN.Certificate.SharedKeys.v19246, maskMove38), (EN.Certificate.SharedKeys.v22781, maskMove39), (EN.Certificate.SharedKeys.v22867, maskMove40), (EN.Certificate.SharedKeys.v26188, maskMove13), (EN.Certificate.SharedKeys.v26254, maskMove14), (EN.Certificate.SharedKeys.v26869, maskMove15), (EN.Certificate.SharedKeys.v26947, maskMove16), (EN.Certificate.SharedKeys.v24662, maskMove53), (EN.Certificate.SharedKeys.v24828, maskMove54), (EN.Certificate.SharedKeys.v25823, maskMove55), (EN.Certificate.SharedKeys.v26488, maskMove94), (EN.Certificate.SharedKeys.v28162, maskMove21), (EN.Certificate.SharedKeys.v28228, maskMove22), (EN.Certificate.SharedKeys.v28946, maskMove23), (EN.Certificate.SharedKeys.v28992, maskMove24), (EN.Certificate.SharedKeys.v27840, maskMove45), (EN.Certificate.SharedKeys.v27906, maskMove46), (EN.Certificate.SharedKeys.v29030, maskMove47), (EN.Certificate.SharedKeys.v29073, maskMove48), (EN.Certificate.SharedKeys.v29403, maskMove29), (EN.Certificate.SharedKeys.v29481, maskMove30), (EN.Certificate.SharedKeys.v29559, maskMove31), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1070553) 16777216, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05342, maskMove0), (EN.Certificate.SharedKeys.v17954, maskMove98), (EN.Certificate.SharedKeys.v18185, maskMove2), (EN.Certificate.SharedKeys.v18506, maskMove3), (EN.Certificate.SharedKeys.v18907, maskMove4), (EN.Certificate.SharedKeys.v21882, maskMove5), (EN.Certificate.SharedKeys.v22012, maskMove6), (EN.Certificate.SharedKeys.v22569, maskMove7), (EN.Certificate.SharedKeys.v22636, maskMove8), (EN.Certificate.SharedKeys.v25682, maskMove99), (EN.Certificate.SharedKeys.v25713, maskMove10), (EN.Certificate.SharedKeys.v25892, maskMove11), (EN.Certificate.SharedKeys.v25940, maskMove12), (EN.Certificate.SharedKeys.v26188, maskMove13), (EN.Certificate.SharedKeys.v26254, maskMove14), (EN.Certificate.SharedKeys.v26869, maskMove15), (EN.Certificate.SharedKeys.v26947, maskMove16), (EN.Certificate.SharedKeys.v26012, maskMove17), (EN.Certificate.SharedKeys.v26587, maskMove18), (EN.Certificate.SharedKeys.v26146, maskMove19), (EN.Certificate.SharedKeys.v26708, maskMove20), (EN.Certificate.SharedKeys.v28162, maskMove21), (EN.Certificate.SharedKeys.v28228, maskMove22), (EN.Certificate.SharedKeys.v28946, maskMove23), (EN.Certificate.SharedKeys.v28992, maskMove24), (EN.Certificate.SharedKeys.v29127, maskMove25), (EN.Certificate.SharedKeys.v29193, maskMove26), (EN.Certificate.SharedKeys.v29259, maskMove27), (EN.Certificate.SharedKeys.v29337, maskMove28), (EN.Certificate.SharedKeys.v29403, maskMove29), (EN.Certificate.SharedKeys.v29481, maskMove30), (EN.Certificate.SharedKeys.v29559, maskMove31), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1328729) 67108864, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05341, maskMove0), (EN.Certificate.SharedKeys.v18140, maskMove33), (EN.Certificate.SharedKeys.v18328, maskMove34), (EN.Certificate.SharedKeys.v22129, maskMove35), (EN.Certificate.SharedKeys.v22305, maskMove36), (EN.Certificate.SharedKeys.v19077, maskMove37), (EN.Certificate.SharedKeys.v19246, maskMove38), (EN.Certificate.SharedKeys.v22781, maskMove39), (EN.Certificate.SharedKeys.v22867, maskMove40), (EN.Certificate.SharedKeys.v25682, maskMove99), (EN.Certificate.SharedKeys.v25713, maskMove10), (EN.Certificate.SharedKeys.v25892, maskMove11), (EN.Certificate.SharedKeys.v25940, maskMove12), (EN.Certificate.SharedKeys.v26188, maskMove13), (EN.Certificate.SharedKeys.v26254, maskMove14), (EN.Certificate.SharedKeys.v26869, maskMove15), (EN.Certificate.SharedKeys.v26947, maskMove16), (EN.Certificate.SharedKeys.v27534, maskMove41), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v28339, maskMove43), (EN.Certificate.SharedKeys.v28405, maskMove44), (EN.Certificate.SharedKeys.v27840, maskMove45), (EN.Certificate.SharedKeys.v27906, maskMove46), (EN.Certificate.SharedKeys.v29030, maskMove47), (EN.Certificate.SharedKeys.v29073, maskMove48), (EN.Certificate.SharedKeys.v29127, maskMove25), (EN.Certificate.SharedKeys.v29193, maskMove26), (EN.Certificate.SharedKeys.v29259, maskMove27), (EN.Certificate.SharedKeys.v29337, maskMove28), (EN.Certificate.SharedKeys.v29403, maskMove29), (EN.Certificate.SharedKeys.v29481, maskMove30), (EN.Certificate.SharedKeys.v29559, maskMove31), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-202729) 67108864, #[(⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05340, maskMove0), (EN.Certificate.SharedKeys.v21843, maskMove49), (EN.Certificate.SharedKeys.v24201, maskMove50), (EN.Certificate.SharedKeys.v22256, maskMove51), (EN.Certificate.SharedKeys.v24262, maskMove93), (EN.Certificate.SharedKeys.v24662, maskMove53), (EN.Certificate.SharedKeys.v24828, maskMove54), (EN.Certificate.SharedKeys.v25823, maskMove55), (EN.Certificate.SharedKeys.v26488, maskMove94), (EN.Certificate.SharedKeys.v26012, maskMove17), (EN.Certificate.SharedKeys.v26587, maskMove18), (EN.Certificate.SharedKeys.v26146, maskMove19), (EN.Certificate.SharedKeys.v26708, maskMove20), (EN.Certificate.SharedKeys.v28162, maskMove21), (EN.Certificate.SharedKeys.v28228, maskMove22), (EN.Certificate.SharedKeys.v28946, maskMove23), (EN.Certificate.SharedKeys.v28992, maskMove24), (EN.Certificate.SharedKeys.v27534, maskMove41), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v28339, maskMove43), (EN.Certificate.SharedKeys.v28405, maskMove44), (EN.Certificate.SharedKeys.v27840, maskMove45), (EN.Certificate.SharedKeys.v27906, maskMove46), (EN.Certificate.SharedKeys.v29030, maskMove47), (EN.Certificate.SharedKeys.v29073, maskMove48), (EN.Certificate.SharedKeys.v29127, maskMove25), (EN.Certificate.SharedKeys.v29193, maskMove26), (EN.Certificate.SharedKeys.v29259, maskMove27), (EN.Certificate.SharedKeys.v29337, maskMove28), (EN.Certificate.SharedKeys.v29403, maskMove29), (EN.Certificate.SharedKeys.v29481, maskMove30), (EN.Certificate.SharedKeys.v29559, maskMove31), (EN.Certificate.SharedKeys.v29650, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-22215) 8388608, #[(⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01654, maskMove57), (EN.Certificate.SharedKeys.v04195, maskMove58), (EN.Certificate.SharedKeys.v04433, maskMove100), (EN.Certificate.SharedKeys.v05788, maskMove60), (EN.Certificate.SharedKeys.v06951, maskMove61), (EN.Certificate.SharedKeys.v05792, maskMove62), (EN.Certificate.SharedKeys.v06956, maskMove101), (EN.Certificate.SharedKeys.v08521, maskMove64), (EN.Certificate.SharedKeys.v09452, maskMove65), (EN.Certificate.SharedKeys.v07345, maskMove66), (EN.Certificate.SharedKeys.v07970, maskMove67), (EN.Certificate.SharedKeys.v10153, maskMove68), (EN.Certificate.SharedKeys.v10847, maskMove69), (EN.Certificate.SharedKeys.v10158, maskMove70), (EN.Certificate.SharedKeys.v10852, maskMove71), (EN.Certificate.SharedKeys.v11417, maskMove72), (EN.Certificate.SharedKeys.v11746, maskMove73)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-622657) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01645, maskMove57), (EN.Certificate.SharedKeys.v05351, maskMove86), (EN.Certificate.SharedKeys.v05788, maskMove60), (EN.Certificate.SharedKeys.v06561, maskMove83), (EN.Certificate.SharedKeys.v06951, maskMove61), (EN.Certificate.SharedKeys.v08429, maskMove76), (EN.Certificate.SharedKeys.v08521, maskMove64), (EN.Certificate.SharedKeys.v09287, maskMove77), (EN.Certificate.SharedKeys.v09452, maskMove65), (EN.Certificate.SharedKeys.v09921, maskMove87), (EN.Certificate.SharedKeys.v10153, maskMove68), (EN.Certificate.SharedKeys.v10554, maskMove85), (EN.Certificate.SharedKeys.v10847, maskMove69), (EN.Certificate.SharedKeys.v11192, maskMove80), (EN.Certificate.SharedKeys.v11417, maskMove72), (EN.Certificate.SharedKeys.v11591, maskMove81), (EN.Certificate.SharedKeys.v11746, maskMove73)]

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

end EN.Certificate.ReplayDegreeRows.Rows05536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05552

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
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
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
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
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
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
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
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-955455) 33554432, #[(⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01649, maskMove0), (EN.Certificate.SharedKeys.v04305, maskMove1), (EN.Certificate.SharedKeys.v04433, maskMove2), (EN.Certificate.SharedKeys.v06561, maskMove3), (EN.Certificate.SharedKeys.v06951, maskMove4), (EN.Certificate.SharedKeys.v06573, maskMove5), (EN.Certificate.SharedKeys.v06956, maskMove6), (EN.Certificate.SharedKeys.v09287, maskMove7), (EN.Certificate.SharedKeys.v09452, maskMove8), (EN.Certificate.SharedKeys.v07667, maskMove9), (EN.Certificate.SharedKeys.v07970, maskMove10), (EN.Certificate.SharedKeys.v10554, maskMove11), (EN.Certificate.SharedKeys.v10847, maskMove12), (EN.Certificate.SharedKeys.v10559, maskMove13), (EN.Certificate.SharedKeys.v10852, maskMove14), (EN.Certificate.SharedKeys.v11591, maskMove15), (EN.Certificate.SharedKeys.v11746, maskMove16)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4274537) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01644, maskMove0), (EN.Certificate.SharedKeys.v05363, maskMove17), (EN.Certificate.SharedKeys.v05792, maskMove18), (EN.Certificate.SharedKeys.v06573, maskMove5), (EN.Certificate.SharedKeys.v06956, maskMove6), (EN.Certificate.SharedKeys.v08429, maskMove19), (EN.Certificate.SharedKeys.v08521, maskMove20), (EN.Certificate.SharedKeys.v09287, maskMove7), (EN.Certificate.SharedKeys.v09452, maskMove8), (EN.Certificate.SharedKeys.v09926, maskMove21), (EN.Certificate.SharedKeys.v10158, maskMove22), (EN.Certificate.SharedKeys.v10559, maskMove13), (EN.Certificate.SharedKeys.v10852, maskMove14), (EN.Certificate.SharedKeys.v11192, maskMove23), (EN.Certificate.SharedKeys.v11417, maskMove24), (EN.Certificate.SharedKeys.v11591, maskMove15), (EN.Certificate.SharedKeys.v11746, maskMove16)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1429005) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01643, maskMove0), (EN.Certificate.SharedKeys.v07144, maskMove25), (EN.Certificate.SharedKeys.v07345, maskMove26), (EN.Certificate.SharedKeys.v07667, maskMove9), (EN.Certificate.SharedKeys.v07970, maskMove10), (EN.Certificate.SharedKeys.v09921, maskMove27), (EN.Certificate.SharedKeys.v10153, maskMove28), (EN.Certificate.SharedKeys.v10554, maskMove11), (EN.Certificate.SharedKeys.v10847, maskMove12), (EN.Certificate.SharedKeys.v09926, maskMove21), (EN.Certificate.SharedKeys.v10158, maskMove22), (EN.Certificate.SharedKeys.v10559, maskMove13), (EN.Certificate.SharedKeys.v10852, maskMove14), (EN.Certificate.SharedKeys.v11192, maskMove23), (EN.Certificate.SharedKeys.v11417, maskMove24), (EN.Certificate.SharedKeys.v11591, maskMove15), (EN.Certificate.SharedKeys.v11746, maskMove16)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-6016353) 67108864, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05352, maskMove29), (EN.Certificate.SharedKeys.v16324, maskMove30), (EN.Certificate.SharedKeys.v17000, maskMove31), (EN.Certificate.SharedKeys.v17101, maskMove32), (EN.Certificate.SharedKeys.v18592, maskMove33), (EN.Certificate.SharedKeys.v18186, maskMove34), (EN.Certificate.SharedKeys.v18908, maskMove35), (EN.Certificate.SharedKeys.v22013, maskMove36), (EN.Certificate.SharedKeys.v22637, maskMove37), (EN.Certificate.SharedKeys.v18329, maskMove38), (EN.Certificate.SharedKeys.v22306, maskMove39), (EN.Certificate.SharedKeys.v19247, maskMove40), (EN.Certificate.SharedKeys.v22868, maskMove41), (EN.Certificate.SharedKeys.v25714, maskMove42), (EN.Certificate.SharedKeys.v25942, maskMove43), (EN.Certificate.SharedKeys.v26258, maskMove44), (EN.Certificate.SharedKeys.v26952, maskMove45), (EN.Certificate.SharedKeys.v24186, maskMove46), (EN.Certificate.SharedKeys.v24248, maskMove47), (EN.Certificate.SharedKeys.v24830, maskMove48), (EN.Certificate.SharedKeys.v26471, maskMove49), (EN.Certificate.SharedKeys.v26557, maskMove50), (EN.Certificate.SharedKeys.v26678, maskMove51), (EN.Certificate.SharedKeys.v28232, maskMove52), (EN.Certificate.SharedKeys.v28994, maskMove53), (EN.Certificate.SharedKeys.v27592, maskMove54), (EN.Certificate.SharedKeys.v28409, maskMove55), (EN.Certificate.SharedKeys.v27910, maskMove56), (EN.Certificate.SharedKeys.v29075, maskMove57), (EN.Certificate.SharedKeys.v29194, maskMove58), (EN.Certificate.SharedKeys.v29338, maskMove59), (EN.Certificate.SharedKeys.v29482, maskMove60), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1285259) 67108864, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05351, maskMove29), (EN.Certificate.SharedKeys.v16448, maskMove62), (EN.Certificate.SharedKeys.v17000, maskMove31), (EN.Certificate.SharedKeys.v18416, maskMove63), (EN.Certificate.SharedKeys.v18592, maskMove33), (EN.Certificate.SharedKeys.v18481, maskMove64), (EN.Certificate.SharedKeys.v18908, maskMove35), (EN.Certificate.SharedKeys.v22558, maskMove65), (EN.Certificate.SharedKeys.v22637, maskMove37), (EN.Certificate.SharedKeys.v22130, maskMove66), (EN.Certificate.SharedKeys.v22306, maskMove39), (EN.Certificate.SharedKeys.v22782, maskMove67), (EN.Certificate.SharedKeys.v22868, maskMove41), (EN.Certificate.SharedKeys.v25894, maskMove68), (EN.Certificate.SharedKeys.v25942, maskMove43), (EN.Certificate.SharedKeys.v26874, maskMove69), (EN.Certificate.SharedKeys.v26952, maskMove45), (EN.Certificate.SharedKeys.v22238, maskMove70), (EN.Certificate.SharedKeys.v24248, maskMove47), (EN.Certificate.SharedKeys.v25797, maskMove71), (EN.Certificate.SharedKeys.v26471, maskMove49), (EN.Certificate.SharedKeys.v26128, maskMove72), (EN.Certificate.SharedKeys.v26678, maskMove51), (EN.Certificate.SharedKeys.v28948, maskMove73), (EN.Certificate.SharedKeys.v28994, maskMove53), (EN.Certificate.SharedKeys.v28343, maskMove74), (EN.Certificate.SharedKeys.v28409, maskMove55), (EN.Certificate.SharedKeys.v29032, maskMove75), (EN.Certificate.SharedKeys.v29075, maskMove57), (EN.Certificate.SharedKeys.v29260, maskMove76), (EN.Certificate.SharedKeys.v29338, maskMove59), (EN.Certificate.SharedKeys.v29560, maskMove77), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3025939) 67108864, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05350, maskMove29), (EN.Certificate.SharedKeys.v16885, maskMove78), (EN.Certificate.SharedKeys.v17101, maskMove32), (EN.Certificate.SharedKeys.v18416, maskMove63), (EN.Certificate.SharedKeys.v18592, maskMove33), (EN.Certificate.SharedKeys.v21883, maskMove79), (EN.Certificate.SharedKeys.v22013, maskMove36), (EN.Certificate.SharedKeys.v22558, maskMove65), (EN.Certificate.SharedKeys.v22637, maskMove37), (EN.Certificate.SharedKeys.v19078, maskMove80), (EN.Certificate.SharedKeys.v19247, maskMove40), (EN.Certificate.SharedKeys.v22782, maskMove67), (EN.Certificate.SharedKeys.v22868, maskMove41), (EN.Certificate.SharedKeys.v26192, maskMove81), (EN.Certificate.SharedKeys.v26258, maskMove44), (EN.Certificate.SharedKeys.v26874, maskMove69), (EN.Certificate.SharedKeys.v26952, maskMove45), (EN.Certificate.SharedKeys.v24658, maskMove82), (EN.Certificate.SharedKeys.v24830, maskMove48), (EN.Certificate.SharedKeys.v25797, maskMove71), (EN.Certificate.SharedKeys.v26471, maskMove49), (EN.Certificate.SharedKeys.v28166, maskMove83), (EN.Certificate.SharedKeys.v28232, maskMove52), (EN.Certificate.SharedKeys.v28948, maskMove73), (EN.Certificate.SharedKeys.v28994, maskMove53), (EN.Certificate.SharedKeys.v27844, maskMove84), (EN.Certificate.SharedKeys.v27910, maskMove56), (EN.Certificate.SharedKeys.v29032, maskMove75), (EN.Certificate.SharedKeys.v29075, maskMove57), (EN.Certificate.SharedKeys.v29404, maskMove85), (EN.Certificate.SharedKeys.v29482, maskMove60), (EN.Certificate.SharedKeys.v29560, maskMove77), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1430511) 16777216, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05349, maskMove29), (EN.Certificate.SharedKeys.v17955, maskMove86), (EN.Certificate.SharedKeys.v18186, maskMove34), (EN.Certificate.SharedKeys.v18481, maskMove64), (EN.Certificate.SharedKeys.v18908, maskMove35), (EN.Certificate.SharedKeys.v21883, maskMove79), (EN.Certificate.SharedKeys.v22013, maskMove36), (EN.Certificate.SharedKeys.v22558, maskMove65), (EN.Certificate.SharedKeys.v22637, maskMove37), (EN.Certificate.SharedKeys.v25683, maskMove87), (EN.Certificate.SharedKeys.v25714, maskMove42), (EN.Certificate.SharedKeys.v25894, maskMove68), (EN.Certificate.SharedKeys.v25942, maskMove43), (EN.Certificate.SharedKeys.v26192, maskMove81), (EN.Certificate.SharedKeys.v26258, maskMove44), (EN.Certificate.SharedKeys.v26874, maskMove69), (EN.Certificate.SharedKeys.v26952, maskMove45), (EN.Certificate.SharedKeys.v25994, maskMove88), (EN.Certificate.SharedKeys.v26557, maskMove50), (EN.Certificate.SharedKeys.v26128, maskMove72), (EN.Certificate.SharedKeys.v26678, maskMove51), (EN.Certificate.SharedKeys.v28166, maskMove83), (EN.Certificate.SharedKeys.v28232, maskMove52), (EN.Certificate.SharedKeys.v28948, maskMove73), (EN.Certificate.SharedKeys.v28994, maskMove53), (EN.Certificate.SharedKeys.v29128, maskMove89), (EN.Certificate.SharedKeys.v29194, maskMove58), (EN.Certificate.SharedKeys.v29260, maskMove76), (EN.Certificate.SharedKeys.v29338, maskMove59), (EN.Certificate.SharedKeys.v29404, maskMove85), (EN.Certificate.SharedKeys.v29482, maskMove60), (EN.Certificate.SharedKeys.v29560, maskMove77), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1668933) 16777216, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05348, maskMove29), (EN.Certificate.SharedKeys.v18143, maskMove90), (EN.Certificate.SharedKeys.v18329, maskMove38), (EN.Certificate.SharedKeys.v22130, maskMove66), (EN.Certificate.SharedKeys.v22306, maskMove39), (EN.Certificate.SharedKeys.v19078, maskMove80), (EN.Certificate.SharedKeys.v19247, maskMove40), (EN.Certificate.SharedKeys.v22782, maskMove67), (EN.Certificate.SharedKeys.v22868, maskMove41), (EN.Certificate.SharedKeys.v25683, maskMove87), (EN.Certificate.SharedKeys.v25714, maskMove42), (EN.Certificate.SharedKeys.v25894, maskMove68), (EN.Certificate.SharedKeys.v25942, maskMove43), (EN.Certificate.SharedKeys.v26192, maskMove81), (EN.Certificate.SharedKeys.v26258, maskMove44), (EN.Certificate.SharedKeys.v26874, maskMove69), (EN.Certificate.SharedKeys.v26952, maskMove45), (EN.Certificate.SharedKeys.v27537, maskMove91), (EN.Certificate.SharedKeys.v27592, maskMove54), (EN.Certificate.SharedKeys.v28343, maskMove74), (EN.Certificate.SharedKeys.v28409, maskMove55), (EN.Certificate.SharedKeys.v27844, maskMove84), (EN.Certificate.SharedKeys.v27910, maskMove56), (EN.Certificate.SharedKeys.v29032, maskMove75), (EN.Certificate.SharedKeys.v29075, maskMove57), (EN.Certificate.SharedKeys.v29128, maskMove89), (EN.Certificate.SharedKeys.v29194, maskMove58), (EN.Certificate.SharedKeys.v29260, maskMove76), (EN.Certificate.SharedKeys.v29338, maskMove59), (EN.Certificate.SharedKeys.v29404, maskMove85), (EN.Certificate.SharedKeys.v29482, maskMove60), (EN.Certificate.SharedKeys.v29560, maskMove77), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-547651) 8388608, #[(⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05347, maskMove29), (EN.Certificate.SharedKeys.v21832, maskMove92), (EN.Certificate.SharedKeys.v24186, maskMove46), (EN.Certificate.SharedKeys.v22238, maskMove70), (EN.Certificate.SharedKeys.v24248, maskMove47), (EN.Certificate.SharedKeys.v24658, maskMove82), (EN.Certificate.SharedKeys.v24830, maskMove48), (EN.Certificate.SharedKeys.v25797, maskMove71), (EN.Certificate.SharedKeys.v26471, maskMove49), (EN.Certificate.SharedKeys.v25994, maskMove88), (EN.Certificate.SharedKeys.v26557, maskMove50), (EN.Certificate.SharedKeys.v26128, maskMove72), (EN.Certificate.SharedKeys.v26678, maskMove51), (EN.Certificate.SharedKeys.v28166, maskMove83), (EN.Certificate.SharedKeys.v28232, maskMove52), (EN.Certificate.SharedKeys.v28948, maskMove73), (EN.Certificate.SharedKeys.v28994, maskMove53), (EN.Certificate.SharedKeys.v27537, maskMove91), (EN.Certificate.SharedKeys.v27592, maskMove54), (EN.Certificate.SharedKeys.v28343, maskMove74), (EN.Certificate.SharedKeys.v28409, maskMove55), (EN.Certificate.SharedKeys.v27844, maskMove84), (EN.Certificate.SharedKeys.v27910, maskMove56), (EN.Certificate.SharedKeys.v29032, maskMove75), (EN.Certificate.SharedKeys.v29075, maskMove57), (EN.Certificate.SharedKeys.v29128, maskMove89), (EN.Certificate.SharedKeys.v29194, maskMove58), (EN.Certificate.SharedKeys.v29260, maskMove76), (EN.Certificate.SharedKeys.v29338, maskMove59), (EN.Certificate.SharedKeys.v29404, maskMove85), (EN.Certificate.SharedKeys.v29482, maskMove60), (EN.Certificate.SharedKeys.v29560, maskMove77), (EN.Certificate.SharedKeys.v29651, maskMove61)]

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
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3767555) 33554432, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05359, maskMove29), (EN.Certificate.SharedKeys.v16325, maskMove30), (EN.Certificate.SharedKeys.v17002, maskMove31), (EN.Certificate.SharedKeys.v17103, maskMove32), (EN.Certificate.SharedKeys.v18594, maskMove33), (EN.Certificate.SharedKeys.v18187, maskMove34), (EN.Certificate.SharedKeys.v18909, maskMove35), (EN.Certificate.SharedKeys.v22014, maskMove36), (EN.Certificate.SharedKeys.v22638, maskMove37), (EN.Certificate.SharedKeys.v18331, maskMove38), (EN.Certificate.SharedKeys.v22309, maskMove39), (EN.Certificate.SharedKeys.v19249, maskMove40), (EN.Certificate.SharedKeys.v22871, maskMove41), (EN.Certificate.SharedKeys.v25715, maskMove42), (EN.Certificate.SharedKeys.v25943, maskMove43), (EN.Certificate.SharedKeys.v26260, maskMove44), (EN.Certificate.SharedKeys.v26953, maskMove45), (EN.Certificate.SharedKeys.v24192, maskMove46), (EN.Certificate.SharedKeys.v24254, maskMove47), (EN.Certificate.SharedKeys.v24833, maskMove48), (EN.Certificate.SharedKeys.v26478, maskMove49), (EN.Certificate.SharedKeys.v26565, maskMove50), (EN.Certificate.SharedKeys.v26686, maskMove51), (EN.Certificate.SharedKeys.v28233, maskMove52), (EN.Certificate.SharedKeys.v28995, maskMove53), (EN.Certificate.SharedKeys.v27594, maskMove54), (EN.Certificate.SharedKeys.v28411, maskMove55), (EN.Certificate.SharedKeys.v27912, maskMove56), (EN.Certificate.SharedKeys.v29077, maskMove57), (EN.Certificate.SharedKeys.v29195, maskMove58), (EN.Certificate.SharedKeys.v29339, maskMove59), (EN.Certificate.SharedKeys.v29483, maskMove60), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (78947) 4194304, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05358, maskMove29), (EN.Certificate.SharedKeys.v16454, maskMove62), (EN.Certificate.SharedKeys.v17002, maskMove31), (EN.Certificate.SharedKeys.v18426, maskMove93), (EN.Certificate.SharedKeys.v18594, maskMove33), (EN.Certificate.SharedKeys.v18494, maskMove64), (EN.Certificate.SharedKeys.v18909, maskMove35), (EN.Certificate.SharedKeys.v22570, maskMove94), (EN.Certificate.SharedKeys.v22638, maskMove37), (EN.Certificate.SharedKeys.v22132, maskMove66), (EN.Certificate.SharedKeys.v22309, maskMove39), (EN.Certificate.SharedKeys.v22786, maskMove67), (EN.Certificate.SharedKeys.v22871, maskMove41), (EN.Certificate.SharedKeys.v25895, maskMove68), (EN.Certificate.SharedKeys.v25943, maskMove43), (EN.Certificate.SharedKeys.v26875, maskMove69), (EN.Certificate.SharedKeys.v26953, maskMove45), (EN.Certificate.SharedKeys.v22251, maskMove70), (EN.Certificate.SharedKeys.v24254, maskMove47), (EN.Certificate.SharedKeys.v25812, maskMove71), (EN.Certificate.SharedKeys.v26478, maskMove49), (EN.Certificate.SharedKeys.v26135, maskMove72), (EN.Certificate.SharedKeys.v26686, maskMove51), (EN.Certificate.SharedKeys.v28949, maskMove73), (EN.Certificate.SharedKeys.v28995, maskMove53), (EN.Certificate.SharedKeys.v28345, maskMove74), (EN.Certificate.SharedKeys.v28411, maskMove55), (EN.Certificate.SharedKeys.v29034, maskMove75), (EN.Certificate.SharedKeys.v29077, maskMove57), (EN.Certificate.SharedKeys.v29261, maskMove76), (EN.Certificate.SharedKeys.v29339, maskMove59), (EN.Certificate.SharedKeys.v29561, maskMove77), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-456789) 67108864, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05357, maskMove29), (EN.Certificate.SharedKeys.v16894, maskMove95), (EN.Certificate.SharedKeys.v17103, maskMove32), (EN.Certificate.SharedKeys.v18426, maskMove93), (EN.Certificate.SharedKeys.v18594, maskMove33), (EN.Certificate.SharedKeys.v21884, maskMove79), (EN.Certificate.SharedKeys.v22014, maskMove36), (EN.Certificate.SharedKeys.v22570, maskMove94), (EN.Certificate.SharedKeys.v22638, maskMove37), (EN.Certificate.SharedKeys.v19081, maskMove80), (EN.Certificate.SharedKeys.v19249, maskMove40), (EN.Certificate.SharedKeys.v22786, maskMove67), (EN.Certificate.SharedKeys.v22871, maskMove41), (EN.Certificate.SharedKeys.v26194, maskMove81), (EN.Certificate.SharedKeys.v26260, maskMove44), (EN.Certificate.SharedKeys.v26875, maskMove69), (EN.Certificate.SharedKeys.v26953, maskMove45), (EN.Certificate.SharedKeys.v24666, maskMove96), (EN.Certificate.SharedKeys.v24833, maskMove48), (EN.Certificate.SharedKeys.v25812, maskMove71), (EN.Certificate.SharedKeys.v26478, maskMove49), (EN.Certificate.SharedKeys.v28167, maskMove83), (EN.Certificate.SharedKeys.v28233, maskMove52), (EN.Certificate.SharedKeys.v28949, maskMove73), (EN.Certificate.SharedKeys.v28995, maskMove53), (EN.Certificate.SharedKeys.v27846, maskMove84), (EN.Certificate.SharedKeys.v27912, maskMove56), (EN.Certificate.SharedKeys.v29034, maskMove75), (EN.Certificate.SharedKeys.v29077, maskMove57), (EN.Certificate.SharedKeys.v29405, maskMove85), (EN.Certificate.SharedKeys.v29483, maskMove60), (EN.Certificate.SharedKeys.v29561, maskMove77), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-734371) 67108864, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05356, maskMove29), (EN.Certificate.SharedKeys.v17956, maskMove86), (EN.Certificate.SharedKeys.v18187, maskMove34), (EN.Certificate.SharedKeys.v18494, maskMove64), (EN.Certificate.SharedKeys.v18909, maskMove35), (EN.Certificate.SharedKeys.v21884, maskMove79), (EN.Certificate.SharedKeys.v22014, maskMove36), (EN.Certificate.SharedKeys.v22570, maskMove94), (EN.Certificate.SharedKeys.v22638, maskMove37), (EN.Certificate.SharedKeys.v25684, maskMove87), (EN.Certificate.SharedKeys.v25715, maskMove42), (EN.Certificate.SharedKeys.v25895, maskMove68), (EN.Certificate.SharedKeys.v25943, maskMove43), (EN.Certificate.SharedKeys.v26194, maskMove81), (EN.Certificate.SharedKeys.v26260, maskMove44), (EN.Certificate.SharedKeys.v26875, maskMove69), (EN.Certificate.SharedKeys.v26953, maskMove45), (EN.Certificate.SharedKeys.v26001, maskMove88), (EN.Certificate.SharedKeys.v26565, maskMove50), (EN.Certificate.SharedKeys.v26135, maskMove72), (EN.Certificate.SharedKeys.v26686, maskMove51), (EN.Certificate.SharedKeys.v28167, maskMove83), (EN.Certificate.SharedKeys.v28233, maskMove52), (EN.Certificate.SharedKeys.v28949, maskMove73), (EN.Certificate.SharedKeys.v28995, maskMove53), (EN.Certificate.SharedKeys.v29129, maskMove89), (EN.Certificate.SharedKeys.v29195, maskMove58), (EN.Certificate.SharedKeys.v29261, maskMove76), (EN.Certificate.SharedKeys.v29339, maskMove59), (EN.Certificate.SharedKeys.v29405, maskMove85), (EN.Certificate.SharedKeys.v29483, maskMove60), (EN.Certificate.SharedKeys.v29561, maskMove77), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-8241247) 67108864, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05355, maskMove29), (EN.Certificate.SharedKeys.v18141, maskMove90), (EN.Certificate.SharedKeys.v18331, maskMove38), (EN.Certificate.SharedKeys.v22132, maskMove66), (EN.Certificate.SharedKeys.v22309, maskMove39), (EN.Certificate.SharedKeys.v19081, maskMove80), (EN.Certificate.SharedKeys.v19249, maskMove40), (EN.Certificate.SharedKeys.v22786, maskMove67), (EN.Certificate.SharedKeys.v22871, maskMove41), (EN.Certificate.SharedKeys.v25684, maskMove87), (EN.Certificate.SharedKeys.v25715, maskMove42), (EN.Certificate.SharedKeys.v25895, maskMove68), (EN.Certificate.SharedKeys.v25943, maskMove43), (EN.Certificate.SharedKeys.v26194, maskMove81), (EN.Certificate.SharedKeys.v26260, maskMove44), (EN.Certificate.SharedKeys.v26875, maskMove69), (EN.Certificate.SharedKeys.v26953, maskMove45), (EN.Certificate.SharedKeys.v27539, maskMove91), (EN.Certificate.SharedKeys.v27594, maskMove54), (EN.Certificate.SharedKeys.v28345, maskMove74), (EN.Certificate.SharedKeys.v28411, maskMove55), (EN.Certificate.SharedKeys.v27846, maskMove84), (EN.Certificate.SharedKeys.v27912, maskMove56), (EN.Certificate.SharedKeys.v29034, maskMove75), (EN.Certificate.SharedKeys.v29077, maskMove57), (EN.Certificate.SharedKeys.v29129, maskMove89), (EN.Certificate.SharedKeys.v29195, maskMove58), (EN.Certificate.SharedKeys.v29261, maskMove76), (EN.Certificate.SharedKeys.v29339, maskMove59), (EN.Certificate.SharedKeys.v29405, maskMove85), (EN.Certificate.SharedKeys.v29483, maskMove60), (EN.Certificate.SharedKeys.v29561, maskMove77), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1581175) 33554432, #[(⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05354, maskMove29), (EN.Certificate.SharedKeys.v21838, maskMove92), (EN.Certificate.SharedKeys.v24192, maskMove46), (EN.Certificate.SharedKeys.v22251, maskMove70), (EN.Certificate.SharedKeys.v24254, maskMove47), (EN.Certificate.SharedKeys.v24666, maskMove96), (EN.Certificate.SharedKeys.v24833, maskMove48), (EN.Certificate.SharedKeys.v25812, maskMove71), (EN.Certificate.SharedKeys.v26478, maskMove49), (EN.Certificate.SharedKeys.v26001, maskMove88), (EN.Certificate.SharedKeys.v26565, maskMove50), (EN.Certificate.SharedKeys.v26135, maskMove72), (EN.Certificate.SharedKeys.v26686, maskMove51), (EN.Certificate.SharedKeys.v28167, maskMove83), (EN.Certificate.SharedKeys.v28233, maskMove52), (EN.Certificate.SharedKeys.v28949, maskMove73), (EN.Certificate.SharedKeys.v28995, maskMove53), (EN.Certificate.SharedKeys.v27539, maskMove91), (EN.Certificate.SharedKeys.v27594, maskMove54), (EN.Certificate.SharedKeys.v28345, maskMove74), (EN.Certificate.SharedKeys.v28411, maskMove55), (EN.Certificate.SharedKeys.v27846, maskMove84), (EN.Certificate.SharedKeys.v27912, maskMove56), (EN.Certificate.SharedKeys.v29034, maskMove75), (EN.Certificate.SharedKeys.v29077, maskMove57), (EN.Certificate.SharedKeys.v29129, maskMove89), (EN.Certificate.SharedKeys.v29195, maskMove58), (EN.Certificate.SharedKeys.v29261, maskMove76), (EN.Certificate.SharedKeys.v29339, maskMove59), (EN.Certificate.SharedKeys.v29405, maskMove85), (EN.Certificate.SharedKeys.v29483, maskMove60), (EN.Certificate.SharedKeys.v29561, maskMove77), (EN.Certificate.SharedKeys.v29652, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1045977) 33554432, #[(⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01653, maskMove0), (EN.Certificate.SharedKeys.v04194, maskMove97), (EN.Certificate.SharedKeys.v04432, maskMove98), (EN.Certificate.SharedKeys.v05787, maskMove99), (EN.Certificate.SharedKeys.v06949, maskMove4), (EN.Certificate.SharedKeys.v05794, maskMove18), (EN.Certificate.SharedKeys.v06957, maskMove100), (EN.Certificate.SharedKeys.v08520, maskMove20), (EN.Certificate.SharedKeys.v09451, maskMove8), (EN.Certificate.SharedKeys.v07344, maskMove26), (EN.Certificate.SharedKeys.v07969, maskMove10), (EN.Certificate.SharedKeys.v10151, maskMove28), (EN.Certificate.SharedKeys.v10845, maskMove12), (EN.Certificate.SharedKeys.v10160, maskMove22), (EN.Certificate.SharedKeys.v10854, maskMove14), (EN.Certificate.SharedKeys.v11416, maskMove24), (EN.Certificate.SharedKeys.v11745, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05552
end
