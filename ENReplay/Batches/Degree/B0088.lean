module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P021
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700
public import ENReplay.Keys.P050

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05632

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
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-281237) 16777216, #[(⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02157, maskMove0), (EN.Certificate.SharedKeys.v05867, maskMove1), (EN.Certificate.SharedKeys.v06744, maskMove2), (EN.Certificate.SharedKeys.v08764, maskMove3), (EN.Certificate.SharedKeys.v09274, maskMove4), (EN.Certificate.SharedKeys.v08766, maskMove5), (EN.Certificate.SharedKeys.v09276, maskMove6), (EN.Certificate.SharedKeys.v12065, maskMove7), (EN.Certificate.SharedKeys.v12184, maskMove8), (EN.Certificate.SharedKeys.v12798, maskMove9), (EN.Certificate.SharedKeys.v12931, maskMove10), (EN.Certificate.SharedKeys.v13568, maskMove11), (EN.Certificate.SharedKeys.v13771, maskMove12), (EN.Certificate.SharedKeys.v13570, maskMove13), (EN.Certificate.SharedKeys.v13773, maskMove14), (EN.Certificate.SharedKeys.v14009, maskMove15), (EN.Certificate.SharedKeys.v14285, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4008229) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02156, maskMove0), (EN.Certificate.SharedKeys.v08542, maskMove17), (EN.Certificate.SharedKeys.v12338, maskMove18), (EN.Certificate.SharedKeys.v10035, maskMove19), (EN.Certificate.SharedKeys.v12713, maskMove20), (EN.Certificate.SharedKeys.v10036, maskMove21), (EN.Certificate.SharedKeys.v12714, maskMove22), (EN.Certificate.SharedKeys.v11070, maskMove23), (EN.Certificate.SharedKeys.v13446, maskMove24), (EN.Certificate.SharedKeys.v12798, maskMove9), (EN.Certificate.SharedKeys.v12931, maskMove10), (EN.Certificate.SharedKeys.v13568, maskMove11), (EN.Certificate.SharedKeys.v13771, maskMove12), (EN.Certificate.SharedKeys.v13570, maskMove13), (EN.Certificate.SharedKeys.v13773, maskMove14), (EN.Certificate.SharedKeys.v14009, maskMove15), (EN.Certificate.SharedKeys.v14285, maskMove16)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-811011) 16777216, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05394, maskMove25), (EN.Certificate.SharedKeys.v16330, maskMove26), (EN.Certificate.SharedKeys.v17011, maskMove27), (EN.Certificate.SharedKeys.v17110, maskMove28), (EN.Certificate.SharedKeys.v18606, maskMove29), (EN.Certificate.SharedKeys.v18194, maskMove30), (EN.Certificate.SharedKeys.v18916, maskMove31), (EN.Certificate.SharedKeys.v22021, maskMove32), (EN.Certificate.SharedKeys.v22647, maskMove33), (EN.Certificate.SharedKeys.v18340, maskMove34), (EN.Certificate.SharedKeys.v22323, maskMove35), (EN.Certificate.SharedKeys.v19257, maskMove36), (EN.Certificate.SharedKeys.v22883, maskMove37), (EN.Certificate.SharedKeys.v25722, maskMove38), (EN.Certificate.SharedKeys.v25954, maskMove39), (EN.Certificate.SharedKeys.v26281, maskMove40), (EN.Certificate.SharedKeys.v26980, maskMove41), (EN.Certificate.SharedKeys.v24190, maskMove42), (EN.Certificate.SharedKeys.v24252, maskMove43), (EN.Certificate.SharedKeys.v24853, maskMove44), (EN.Certificate.SharedKeys.v26476, maskMove45), (EN.Certificate.SharedKeys.v26561, maskMove46), (EN.Certificate.SharedKeys.v26682, maskMove47), (EN.Certificate.SharedKeys.v28253, maskMove48), (EN.Certificate.SharedKeys.v29000, maskMove49), (EN.Certificate.SharedKeys.v27609, maskMove50), (EN.Certificate.SharedKeys.v28432, maskMove51), (EN.Certificate.SharedKeys.v27933, maskMove52), (EN.Certificate.SharedKeys.v29080, maskMove53), (EN.Certificate.SharedKeys.v29200, maskMove54), (EN.Certificate.SharedKeys.v29344, maskMove55), (EN.Certificate.SharedKeys.v29488, maskMove56), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-268601) 16777216, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05393, maskMove25), (EN.Certificate.SharedKeys.v16450, maskMove58), (EN.Certificate.SharedKeys.v17011, maskMove27), (EN.Certificate.SharedKeys.v18425, maskMove59), (EN.Certificate.SharedKeys.v18606, maskMove29), (EN.Certificate.SharedKeys.v18491, maskMove60), (EN.Certificate.SharedKeys.v18916, maskMove31), (EN.Certificate.SharedKeys.v22569, maskMove61), (EN.Certificate.SharedKeys.v22647, maskMove33), (EN.Certificate.SharedKeys.v22141, maskMove62), (EN.Certificate.SharedKeys.v22323, maskMove35), (EN.Certificate.SharedKeys.v22806, maskMove63), (EN.Certificate.SharedKeys.v22883, maskMove37), (EN.Certificate.SharedKeys.v25910, maskMove64), (EN.Certificate.SharedKeys.v25954, maskMove39), (EN.Certificate.SharedKeys.v26902, maskMove65), (EN.Certificate.SharedKeys.v26980, maskMove41), (EN.Certificate.SharedKeys.v22250, maskMove66), (EN.Certificate.SharedKeys.v24252, maskMove43), (EN.Certificate.SharedKeys.v25810, maskMove67), (EN.Certificate.SharedKeys.v26476, maskMove45), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26682, maskMove47), (EN.Certificate.SharedKeys.v28954, maskMove69), (EN.Certificate.SharedKeys.v29000, maskMove49), (EN.Certificate.SharedKeys.v28366, maskMove70), (EN.Certificate.SharedKeys.v28432, maskMove51), (EN.Certificate.SharedKeys.v29037, maskMove71), (EN.Certificate.SharedKeys.v29080, maskMove53), (EN.Certificate.SharedKeys.v29266, maskMove72), (EN.Certificate.SharedKeys.v29344, maskMove55), (EN.Certificate.SharedKeys.v29566, maskMove73), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-8365935) 67108864, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05392, maskMove25), (EN.Certificate.SharedKeys.v16895, maskMove74), (EN.Certificate.SharedKeys.v17110, maskMove28), (EN.Certificate.SharedKeys.v18425, maskMove59), (EN.Certificate.SharedKeys.v18606, maskMove29), (EN.Certificate.SharedKeys.v21893, maskMove75), (EN.Certificate.SharedKeys.v22021, maskMove32), (EN.Certificate.SharedKeys.v22569, maskMove61), (EN.Certificate.SharedKeys.v22647, maskMove33), (EN.Certificate.SharedKeys.v19095, maskMove76), (EN.Certificate.SharedKeys.v19257, maskMove36), (EN.Certificate.SharedKeys.v22806, maskMove63), (EN.Certificate.SharedKeys.v22883, maskMove37), (EN.Certificate.SharedKeys.v26215, maskMove77), (EN.Certificate.SharedKeys.v26281, maskMove40), (EN.Certificate.SharedKeys.v26902, maskMove65), (EN.Certificate.SharedKeys.v26980, maskMove41), (EN.Certificate.SharedKeys.v24672, maskMove78), (EN.Certificate.SharedKeys.v24853, maskMove44), (EN.Certificate.SharedKeys.v25810, maskMove67), (EN.Certificate.SharedKeys.v26476, maskMove45), (EN.Certificate.SharedKeys.v28187, maskMove79), (EN.Certificate.SharedKeys.v28253, maskMove48), (EN.Certificate.SharedKeys.v28954, maskMove69), (EN.Certificate.SharedKeys.v29000, maskMove49), (EN.Certificate.SharedKeys.v27867, maskMove80), (EN.Certificate.SharedKeys.v27933, maskMove52), (EN.Certificate.SharedKeys.v29037, maskMove71), (EN.Certificate.SharedKeys.v29080, maskMove53), (EN.Certificate.SharedKeys.v29410, maskMove81), (EN.Certificate.SharedKeys.v29488, maskMove56), (EN.Certificate.SharedKeys.v29566, maskMove73), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-521485) 8388608, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05391, maskMove25), (EN.Certificate.SharedKeys.v17961, maskMove82), (EN.Certificate.SharedKeys.v18194, maskMove30), (EN.Certificate.SharedKeys.v18491, maskMove60), (EN.Certificate.SharedKeys.v18916, maskMove31), (EN.Certificate.SharedKeys.v21893, maskMove75), (EN.Certificate.SharedKeys.v22021, maskMove32), (EN.Certificate.SharedKeys.v22569, maskMove61), (EN.Certificate.SharedKeys.v22647, maskMove33), (EN.Certificate.SharedKeys.v25691, maskMove83), (EN.Certificate.SharedKeys.v25722, maskMove38), (EN.Certificate.SharedKeys.v25910, maskMove64), (EN.Certificate.SharedKeys.v25954, maskMove39), (EN.Certificate.SharedKeys.v26215, maskMove77), (EN.Certificate.SharedKeys.v26281, maskMove40), (EN.Certificate.SharedKeys.v26902, maskMove65), (EN.Certificate.SharedKeys.v26980, maskMove41), (EN.Certificate.SharedKeys.v25999, maskMove84), (EN.Certificate.SharedKeys.v26561, maskMove46), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26682, maskMove47), (EN.Certificate.SharedKeys.v28187, maskMove79), (EN.Certificate.SharedKeys.v28253, maskMove48), (EN.Certificate.SharedKeys.v28954, maskMove69), (EN.Certificate.SharedKeys.v29000, maskMove49), (EN.Certificate.SharedKeys.v29134, maskMove85), (EN.Certificate.SharedKeys.v29200, maskMove54), (EN.Certificate.SharedKeys.v29266, maskMove72), (EN.Certificate.SharedKeys.v29344, maskMove55), (EN.Certificate.SharedKeys.v29410, maskMove81), (EN.Certificate.SharedKeys.v29488, maskMove56), (EN.Certificate.SharedKeys.v29566, maskMove73), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3437173) 67108864, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05390, maskMove25), (EN.Certificate.SharedKeys.v18145, maskMove86), (EN.Certificate.SharedKeys.v18340, maskMove34), (EN.Certificate.SharedKeys.v22141, maskMove62), (EN.Certificate.SharedKeys.v22323, maskMove35), (EN.Certificate.SharedKeys.v19095, maskMove76), (EN.Certificate.SharedKeys.v19257, maskMove36), (EN.Certificate.SharedKeys.v22806, maskMove63), (EN.Certificate.SharedKeys.v22883, maskMove37), (EN.Certificate.SharedKeys.v25691, maskMove83), (EN.Certificate.SharedKeys.v25722, maskMove38), (EN.Certificate.SharedKeys.v25910, maskMove64), (EN.Certificate.SharedKeys.v25954, maskMove39), (EN.Certificate.SharedKeys.v26215, maskMove77), (EN.Certificate.SharedKeys.v26281, maskMove40), (EN.Certificate.SharedKeys.v26902, maskMove65), (EN.Certificate.SharedKeys.v26980, maskMove41), (EN.Certificate.SharedKeys.v27554, maskMove87), (EN.Certificate.SharedKeys.v27609, maskMove50), (EN.Certificate.SharedKeys.v28366, maskMove70), (EN.Certificate.SharedKeys.v28432, maskMove51), (EN.Certificate.SharedKeys.v27867, maskMove80), (EN.Certificate.SharedKeys.v27933, maskMove52), (EN.Certificate.SharedKeys.v29037, maskMove71), (EN.Certificate.SharedKeys.v29080, maskMove53), (EN.Certificate.SharedKeys.v29134, maskMove85), (EN.Certificate.SharedKeys.v29200, maskMove54), (EN.Certificate.SharedKeys.v29266, maskMove72), (EN.Certificate.SharedKeys.v29344, maskMove55), (EN.Certificate.SharedKeys.v29410, maskMove81), (EN.Certificate.SharedKeys.v29488, maskMove56), (EN.Certificate.SharedKeys.v29566, maskMove73), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (44333) 67108864, #[(⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05389, maskMove25), (EN.Certificate.SharedKeys.v21837, maskMove88), (EN.Certificate.SharedKeys.v24190, maskMove42), (EN.Certificate.SharedKeys.v22250, maskMove66), (EN.Certificate.SharedKeys.v24252, maskMove43), (EN.Certificate.SharedKeys.v24672, maskMove78), (EN.Certificate.SharedKeys.v24853, maskMove44), (EN.Certificate.SharedKeys.v25810, maskMove67), (EN.Certificate.SharedKeys.v26476, maskMove45), (EN.Certificate.SharedKeys.v25999, maskMove84), (EN.Certificate.SharedKeys.v26561, maskMove46), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26682, maskMove47), (EN.Certificate.SharedKeys.v28187, maskMove79), (EN.Certificate.SharedKeys.v28253, maskMove48), (EN.Certificate.SharedKeys.v28954, maskMove69), (EN.Certificate.SharedKeys.v29000, maskMove49), (EN.Certificate.SharedKeys.v27554, maskMove87), (EN.Certificate.SharedKeys.v27609, maskMove50), (EN.Certificate.SharedKeys.v28366, maskMove70), (EN.Certificate.SharedKeys.v28432, maskMove51), (EN.Certificate.SharedKeys.v27867, maskMove80), (EN.Certificate.SharedKeys.v27933, maskMove52), (EN.Certificate.SharedKeys.v29037, maskMove71), (EN.Certificate.SharedKeys.v29080, maskMove53), (EN.Certificate.SharedKeys.v29134, maskMove85), (EN.Certificate.SharedKeys.v29200, maskMove54), (EN.Certificate.SharedKeys.v29266, maskMove72), (EN.Certificate.SharedKeys.v29344, maskMove55), (EN.Certificate.SharedKeys.v29410, maskMove81), (EN.Certificate.SharedKeys.v29488, maskMove56), (EN.Certificate.SharedKeys.v29566, maskMove73), (EN.Certificate.SharedKeys.v29657, maskMove57)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-6103061) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02190, maskMove0), (EN.Certificate.SharedKeys.v05401, maskMove89), (EN.Certificate.SharedKeys.v06583, maskMove90), (EN.Certificate.SharedKeys.v07557, maskMove91), (EN.Certificate.SharedKeys.v09025, maskMove92), (EN.Certificate.SharedKeys.v08794, maskMove5), (EN.Certificate.SharedKeys.v09296, maskMove6), (EN.Certificate.SharedKeys.v12076, maskMove7), (EN.Certificate.SharedKeys.v12195, maskMove8), (EN.Certificate.SharedKeys.v10022, maskMove21), (EN.Certificate.SharedKeys.v12732, maskMove22), (EN.Certificate.SharedKeys.v11063, maskMove23), (EN.Certificate.SharedKeys.v13456, maskMove24), (EN.Certificate.SharedKeys.v13596, maskMove13), (EN.Certificate.SharedKeys.v13799, maskMove14), (EN.Certificate.SharedKeys.v14021, maskMove15), (EN.Certificate.SharedKeys.v14297, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-185415) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02199, maskMove0), (EN.Certificate.SharedKeys.v04617, maskMove93), (EN.Certificate.SharedKeys.v06568, maskMove94), (EN.Certificate.SharedKeys.v06583, maskMove90), (EN.Certificate.SharedKeys.v09025, maskMove92), (EN.Certificate.SharedKeys.v06750, maskMove2), (EN.Certificate.SharedKeys.v09280, maskMove4), (EN.Certificate.SharedKeys.v09296, maskMove6), (EN.Certificate.SharedKeys.v12195, maskMove8), (EN.Certificate.SharedKeys.v12368, maskMove18), (EN.Certificate.SharedKeys.v12726, maskMove20), (EN.Certificate.SharedKeys.v12732, maskMove22), (EN.Certificate.SharedKeys.v13456, maskMove24), (EN.Certificate.SharedKeys.v12949, maskMove10), (EN.Certificate.SharedKeys.v13783, maskMove12), (EN.Certificate.SharedKeys.v13799, maskMove14), (EN.Certificate.SharedKeys.v14297, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-634363) 16777216, #[(⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02194, maskMove0), (EN.Certificate.SharedKeys.v05329, maskMove95), (EN.Certificate.SharedKeys.v06568, maskMove94), (EN.Certificate.SharedKeys.v07557, maskMove91), (EN.Certificate.SharedKeys.v09025, maskMove92), (EN.Certificate.SharedKeys.v08771, maskMove3), (EN.Certificate.SharedKeys.v09280, maskMove4), (EN.Certificate.SharedKeys.v12076, maskMove7), (EN.Certificate.SharedKeys.v12195, maskMove8), (EN.Certificate.SharedKeys.v09972, maskMove19), (EN.Certificate.SharedKeys.v12726, maskMove20), (EN.Certificate.SharedKeys.v11063, maskMove23), (EN.Certificate.SharedKeys.v13456, maskMove24), (EN.Certificate.SharedKeys.v13580, maskMove11), (EN.Certificate.SharedKeys.v13783, maskMove12), (EN.Certificate.SharedKeys.v14021, maskMove15), (EN.Certificate.SharedKeys.v14297, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1417659) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02189, maskMove0), (EN.Certificate.SharedKeys.v05853, maskMove96), (EN.Certificate.SharedKeys.v06750, maskMove2), (EN.Certificate.SharedKeys.v08771, maskMove3), (EN.Certificate.SharedKeys.v09280, maskMove4), (EN.Certificate.SharedKeys.v08794, maskMove5), (EN.Certificate.SharedKeys.v09296, maskMove6), (EN.Certificate.SharedKeys.v12076, maskMove7), (EN.Certificate.SharedKeys.v12195, maskMove8), (EN.Certificate.SharedKeys.v12768, maskMove97), (EN.Certificate.SharedKeys.v12949, maskMove10), (EN.Certificate.SharedKeys.v13580, maskMove11), (EN.Certificate.SharedKeys.v13783, maskMove12), (EN.Certificate.SharedKeys.v13596, maskMove13), (EN.Certificate.SharedKeys.v13799, maskMove14), (EN.Certificate.SharedKeys.v14021, maskMove15), (EN.Certificate.SharedKeys.v14297, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3381463) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02188, maskMove0), (EN.Certificate.SharedKeys.v08567, maskMove17), (EN.Certificate.SharedKeys.v12368, maskMove18), (EN.Certificate.SharedKeys.v09972, maskMove19), (EN.Certificate.SharedKeys.v12726, maskMove20), (EN.Certificate.SharedKeys.v10022, maskMove21), (EN.Certificate.SharedKeys.v12732, maskMove22), (EN.Certificate.SharedKeys.v11063, maskMove23), (EN.Certificate.SharedKeys.v13456, maskMove24), (EN.Certificate.SharedKeys.v12768, maskMove97), (EN.Certificate.SharedKeys.v12949, maskMove10), (EN.Certificate.SharedKeys.v13580, maskMove11), (EN.Certificate.SharedKeys.v13783, maskMove12), (EN.Certificate.SharedKeys.v13596, maskMove13), (EN.Certificate.SharedKeys.v13799, maskMove14), (EN.Certificate.SharedKeys.v14021, maskMove15), (EN.Certificate.SharedKeys.v14297, maskMove16)]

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
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-531433) 8388608, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05401, maskMove25), (EN.Certificate.SharedKeys.v16331, maskMove26), (EN.Certificate.SharedKeys.v17012, maskMove27), (EN.Certificate.SharedKeys.v17109, maskMove28), (EN.Certificate.SharedKeys.v18608, maskMove29), (EN.Certificate.SharedKeys.v18195, maskMove30), (EN.Certificate.SharedKeys.v18917, maskMove31), (EN.Certificate.SharedKeys.v22022, maskMove32), (EN.Certificate.SharedKeys.v22649, maskMove33), (EN.Certificate.SharedKeys.v18338, maskMove34), (EN.Certificate.SharedKeys.v22318, maskMove35), (EN.Certificate.SharedKeys.v19256, maskMove36), (EN.Certificate.SharedKeys.v22880, maskMove37), (EN.Certificate.SharedKeys.v25724, maskMove38), (EN.Certificate.SharedKeys.v25956, maskMove39), (EN.Certificate.SharedKeys.v26280, maskMove40), (EN.Certificate.SharedKeys.v26981, maskMove41), (EN.Certificate.SharedKeys.v24194, maskMove42), (EN.Certificate.SharedKeys.v24255, maskMove43), (EN.Certificate.SharedKeys.v24851, maskMove44), (EN.Certificate.SharedKeys.v26480, maskMove45), (EN.Certificate.SharedKeys.v26568, maskMove46), (EN.Certificate.SharedKeys.v26689, maskMove47), (EN.Certificate.SharedKeys.v28254, maskMove48), (EN.Certificate.SharedKeys.v29001, maskMove49), (EN.Certificate.SharedKeys.v27608, maskMove50), (EN.Certificate.SharedKeys.v28431, maskMove51), (EN.Certificate.SharedKeys.v27932, maskMove52), (EN.Certificate.SharedKeys.v29081, maskMove98), (EN.Certificate.SharedKeys.v29201, maskMove54), (EN.Certificate.SharedKeys.v29345, maskMove55), (EN.Certificate.SharedKeys.v29489, maskMove56), (EN.Certificate.SharedKeys.v29658, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1482541) 67108864, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05400, maskMove25), (EN.Certificate.SharedKeys.v16455, maskMove58), (EN.Certificate.SharedKeys.v17012, maskMove27), (EN.Certificate.SharedKeys.v18427, maskMove59), (EN.Certificate.SharedKeys.v18608, maskMove29), (EN.Certificate.SharedKeys.v18495, maskMove60), (EN.Certificate.SharedKeys.v18917, maskMove31), (EN.Certificate.SharedKeys.v22571, maskMove61), (EN.Certificate.SharedKeys.v22649, maskMove33), (EN.Certificate.SharedKeys.v22139, maskMove62), (EN.Certificate.SharedKeys.v22318, maskMove35), (EN.Certificate.SharedKeys.v22801, maskMove63), (EN.Certificate.SharedKeys.v22880, maskMove37), (EN.Certificate.SharedKeys.v25913, maskMove64), (EN.Certificate.SharedKeys.v25956, maskMove39), (EN.Certificate.SharedKeys.v26903, maskMove65), (EN.Certificate.SharedKeys.v26981, maskMove41), (EN.Certificate.SharedKeys.v22255, maskMove66), (EN.Certificate.SharedKeys.v24255, maskMove43), (EN.Certificate.SharedKeys.v25815, maskMove67), (EN.Certificate.SharedKeys.v26480, maskMove45), (EN.Certificate.SharedKeys.v26138, maskMove68), (EN.Certificate.SharedKeys.v26689, maskMove47), (EN.Certificate.SharedKeys.v28955, maskMove69), (EN.Certificate.SharedKeys.v29001, maskMove49), (EN.Certificate.SharedKeys.v28365, maskMove70), (EN.Certificate.SharedKeys.v28431, maskMove51), (EN.Certificate.SharedKeys.v29038, maskMove99), (EN.Certificate.SharedKeys.v29081, maskMove98), (EN.Certificate.SharedKeys.v29267, maskMove72), (EN.Certificate.SharedKeys.v29345, maskMove55), (EN.Certificate.SharedKeys.v29567, maskMove73), (EN.Certificate.SharedKeys.v29658, maskMove57)]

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
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1073795) 33554432, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05399, maskMove25), (EN.Certificate.SharedKeys.v16891, maskMove100), (EN.Certificate.SharedKeys.v17109, maskMove28), (EN.Certificate.SharedKeys.v18427, maskMove59), (EN.Certificate.SharedKeys.v18608, maskMove29), (EN.Certificate.SharedKeys.v21894, maskMove75), (EN.Certificate.SharedKeys.v22022, maskMove32), (EN.Certificate.SharedKeys.v22571, maskMove61), (EN.Certificate.SharedKeys.v22649, maskMove33), (EN.Certificate.SharedKeys.v19093, maskMove76), (EN.Certificate.SharedKeys.v19256, maskMove36), (EN.Certificate.SharedKeys.v22801, maskMove63), (EN.Certificate.SharedKeys.v22880, maskMove37), (EN.Certificate.SharedKeys.v26214, maskMove77), (EN.Certificate.SharedKeys.v26280, maskMove40), (EN.Certificate.SharedKeys.v26903, maskMove65), (EN.Certificate.SharedKeys.v26981, maskMove41), (EN.Certificate.SharedKeys.v24670, maskMove101), (EN.Certificate.SharedKeys.v24851, maskMove44), (EN.Certificate.SharedKeys.v25815, maskMove67), (EN.Certificate.SharedKeys.v26480, maskMove45), (EN.Certificate.SharedKeys.v28188, maskMove79), (EN.Certificate.SharedKeys.v28254, maskMove48), (EN.Certificate.SharedKeys.v28955, maskMove69), (EN.Certificate.SharedKeys.v29001, maskMove49), (EN.Certificate.SharedKeys.v27866, maskMove80), (EN.Certificate.SharedKeys.v27932, maskMove52), (EN.Certificate.SharedKeys.v29038, maskMove99), (EN.Certificate.SharedKeys.v29081, maskMove98), (EN.Certificate.SharedKeys.v29411, maskMove81), (EN.Certificate.SharedKeys.v29489, maskMove56), (EN.Certificate.SharedKeys.v29567, maskMove73), (EN.Certificate.SharedKeys.v29658, maskMove57)]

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

end EN.Certificate.ReplayDegreeRows.Rows05632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05648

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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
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
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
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
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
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
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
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
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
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
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (917241) 33554432, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05398, maskMove0), (EN.Certificate.SharedKeys.v17960, maskMove1), (EN.Certificate.SharedKeys.v18195, maskMove2), (EN.Certificate.SharedKeys.v18495, maskMove3), (EN.Certificate.SharedKeys.v18917, maskMove4), (EN.Certificate.SharedKeys.v21894, maskMove5), (EN.Certificate.SharedKeys.v22022, maskMove6), (EN.Certificate.SharedKeys.v22571, maskMove7), (EN.Certificate.SharedKeys.v22649, maskMove8), (EN.Certificate.SharedKeys.v25688, maskMove9), (EN.Certificate.SharedKeys.v25724, maskMove10), (EN.Certificate.SharedKeys.v25913, maskMove11), (EN.Certificate.SharedKeys.v25956, maskMove12), (EN.Certificate.SharedKeys.v26214, maskMove13), (EN.Certificate.SharedKeys.v26280, maskMove14), (EN.Certificate.SharedKeys.v26903, maskMove15), (EN.Certificate.SharedKeys.v26981, maskMove16), (EN.Certificate.SharedKeys.v26004, maskMove17), (EN.Certificate.SharedKeys.v26568, maskMove18), (EN.Certificate.SharedKeys.v26138, maskMove19), (EN.Certificate.SharedKeys.v26689, maskMove20), (EN.Certificate.SharedKeys.v28188, maskMove21), (EN.Certificate.SharedKeys.v28254, maskMove22), (EN.Certificate.SharedKeys.v28955, maskMove23), (EN.Certificate.SharedKeys.v29001, maskMove24), (EN.Certificate.SharedKeys.v29135, maskMove25), (EN.Certificate.SharedKeys.v29201, maskMove26), (EN.Certificate.SharedKeys.v29267, maskMove27), (EN.Certificate.SharedKeys.v29345, maskMove28), (EN.Certificate.SharedKeys.v29411, maskMove29), (EN.Certificate.SharedKeys.v29489, maskMove30), (EN.Certificate.SharedKeys.v29567, maskMove31), (EN.Certificate.SharedKeys.v29658, maskMove32)]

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
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4418819) 33554432, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05397, maskMove0), (EN.Certificate.SharedKeys.v18148, maskMove33), (EN.Certificate.SharedKeys.v18338, maskMove34), (EN.Certificate.SharedKeys.v22139, maskMove35), (EN.Certificate.SharedKeys.v22318, maskMove36), (EN.Certificate.SharedKeys.v19093, maskMove37), (EN.Certificate.SharedKeys.v19256, maskMove38), (EN.Certificate.SharedKeys.v22801, maskMove39), (EN.Certificate.SharedKeys.v22880, maskMove40), (EN.Certificate.SharedKeys.v25688, maskMove9), (EN.Certificate.SharedKeys.v25724, maskMove10), (EN.Certificate.SharedKeys.v25913, maskMove11), (EN.Certificate.SharedKeys.v25956, maskMove12), (EN.Certificate.SharedKeys.v26214, maskMove13), (EN.Certificate.SharedKeys.v26280, maskMove14), (EN.Certificate.SharedKeys.v26903, maskMove15), (EN.Certificate.SharedKeys.v26981, maskMove16), (EN.Certificate.SharedKeys.v27553, maskMove41), (EN.Certificate.SharedKeys.v27608, maskMove42), (EN.Certificate.SharedKeys.v28365, maskMove43), (EN.Certificate.SharedKeys.v28431, maskMove44), (EN.Certificate.SharedKeys.v27866, maskMove45), (EN.Certificate.SharedKeys.v27932, maskMove46), (EN.Certificate.SharedKeys.v29038, maskMove47), (EN.Certificate.SharedKeys.v29081, maskMove48), (EN.Certificate.SharedKeys.v29135, maskMove25), (EN.Certificate.SharedKeys.v29201, maskMove26), (EN.Certificate.SharedKeys.v29267, maskMove27), (EN.Certificate.SharedKeys.v29345, maskMove28), (EN.Certificate.SharedKeys.v29411, maskMove29), (EN.Certificate.SharedKeys.v29489, maskMove30), (EN.Certificate.SharedKeys.v29567, maskMove31), (EN.Certificate.SharedKeys.v29658, maskMove32)]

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
  replayPatternAt 4 ⟨695, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-279101) 67108864, #[(⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05396, maskMove0), (EN.Certificate.SharedKeys.v21842, maskMove49), (EN.Certificate.SharedKeys.v24194, maskMove50), (EN.Certificate.SharedKeys.v22255, maskMove51), (EN.Certificate.SharedKeys.v24255, maskMove52), (EN.Certificate.SharedKeys.v24670, maskMove53), (EN.Certificate.SharedKeys.v24851, maskMove54), (EN.Certificate.SharedKeys.v25815, maskMove55), (EN.Certificate.SharedKeys.v26480, maskMove56), (EN.Certificate.SharedKeys.v26004, maskMove17), (EN.Certificate.SharedKeys.v26568, maskMove18), (EN.Certificate.SharedKeys.v26138, maskMove19), (EN.Certificate.SharedKeys.v26689, maskMove20), (EN.Certificate.SharedKeys.v28188, maskMove21), (EN.Certificate.SharedKeys.v28254, maskMove22), (EN.Certificate.SharedKeys.v28955, maskMove23), (EN.Certificate.SharedKeys.v29001, maskMove24), (EN.Certificate.SharedKeys.v27553, maskMove41), (EN.Certificate.SharedKeys.v27608, maskMove42), (EN.Certificate.SharedKeys.v28365, maskMove43), (EN.Certificate.SharedKeys.v28431, maskMove44), (EN.Certificate.SharedKeys.v27866, maskMove45), (EN.Certificate.SharedKeys.v27932, maskMove46), (EN.Certificate.SharedKeys.v29038, maskMove47), (EN.Certificate.SharedKeys.v29081, maskMove48), (EN.Certificate.SharedKeys.v29135, maskMove25), (EN.Certificate.SharedKeys.v29201, maskMove26), (EN.Certificate.SharedKeys.v29267, maskMove27), (EN.Certificate.SharedKeys.v29345, maskMove28), (EN.Certificate.SharedKeys.v29411, maskMove29), (EN.Certificate.SharedKeys.v29489, maskMove30), (EN.Certificate.SharedKeys.v29567, maskMove31), (EN.Certificate.SharedKeys.v29658, maskMove32)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2451507) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00592, maskMove57), (EN.Certificate.SharedKeys.v01674, maskMove58), (EN.Certificate.SharedKeys.v01783, maskMove59), (EN.Certificate.SharedKeys.v03031, maskMove60), (EN.Certificate.SharedKeys.v03346, maskMove61), (EN.Certificate.SharedKeys.v03073, maskMove62), (EN.Certificate.SharedKeys.v03473, maskMove63), (EN.Certificate.SharedKeys.v03613, maskMove64), (EN.Certificate.SharedKeys.v03709, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2196213) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00587, maskMove57), (EN.Certificate.SharedKeys.v02257, maskMove66), (EN.Certificate.SharedKeys.v02937, maskMove67), (EN.Certificate.SharedKeys.v03073, maskMove62), (EN.Certificate.SharedKeys.v03473, maskMove63), (EN.Certificate.SharedKeys.v03101, maskMove68), (EN.Certificate.SharedKeys.v03525, maskMove69), (EN.Certificate.SharedKeys.v03613, maskMove64), (EN.Certificate.SharedKeys.v03709, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1205965) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00602, maskMove57), (EN.Certificate.SharedKeys.v01532, maskMove70), (EN.Certificate.SharedKeys.v01783, maskMove59), (EN.Certificate.SharedKeys.v02793, maskMove71), (EN.Certificate.SharedKeys.v03346, maskMove61), (EN.Certificate.SharedKeys.v02937, maskMove67), (EN.Certificate.SharedKeys.v03473, maskMove63), (EN.Certificate.SharedKeys.v03525, maskMove69), (EN.Certificate.SharedKeys.v03709, maskMove65)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2050005) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00589, maskMove57), (EN.Certificate.SharedKeys.v02036, maskMove72), (EN.Certificate.SharedKeys.v02793, maskMove71), (EN.Certificate.SharedKeys.v03031, maskMove60), (EN.Certificate.SharedKeys.v03346, maskMove61), (EN.Certificate.SharedKeys.v03101, maskMove68), (EN.Certificate.SharedKeys.v03525, maskMove69), (EN.Certificate.SharedKeys.v03613, maskMove64), (EN.Certificate.SharedKeys.v03709, maskMove65)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-17603) 4194304, #[(⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02248, maskMove73), (EN.Certificate.SharedKeys.v05408, maskMove74), (EN.Certificate.SharedKeys.v06653, maskMove75), (EN.Certificate.SharedKeys.v07533, maskMove76), (EN.Certificate.SharedKeys.v09079, maskMove77), (EN.Certificate.SharedKeys.v08892, maskMove78), (EN.Certificate.SharedKeys.v09350, maskMove79), (EN.Certificate.SharedKeys.v12105, maskMove80), (EN.Certificate.SharedKeys.v12226, maskMove81), (EN.Certificate.SharedKeys.v10015, maskMove82), (EN.Certificate.SharedKeys.v12741, maskMove83), (EN.Certificate.SharedKeys.v11051, maskMove84), (EN.Certificate.SharedKeys.v13447, maskMove85), (EN.Certificate.SharedKeys.v13621, maskMove86), (EN.Certificate.SharedKeys.v13824, maskMove87), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-831019) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02257, maskMove73), (EN.Certificate.SharedKeys.v04634, maskMove90), (EN.Certificate.SharedKeys.v06617, maskMove91), (EN.Certificate.SharedKeys.v06653, maskMove75), (EN.Certificate.SharedKeys.v09079, maskMove77), (EN.Certificate.SharedKeys.v06769, maskMove92), (EN.Certificate.SharedKeys.v09300, maskMove93), (EN.Certificate.SharedKeys.v09350, maskMove79), (EN.Certificate.SharedKeys.v12226, maskMove81), (EN.Certificate.SharedKeys.v12437, maskMove94), (EN.Certificate.SharedKeys.v12715, maskMove95), (EN.Certificate.SharedKeys.v12741, maskMove83), (EN.Certificate.SharedKeys.v13447, maskMove85), (EN.Certificate.SharedKeys.v13006, maskMove96), (EN.Certificate.SharedKeys.v13804, maskMove97), (EN.Certificate.SharedKeys.v13824, maskMove87), (EN.Certificate.SharedKeys.v14317, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-293523) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02252, maskMove73), (EN.Certificate.SharedKeys.v05308, maskMove98), (EN.Certificate.SharedKeys.v06617, maskMove91), (EN.Certificate.SharedKeys.v07533, maskMove76), (EN.Certificate.SharedKeys.v09079, maskMove77), (EN.Certificate.SharedKeys.v08806, maskMove99), (EN.Certificate.SharedKeys.v09300, maskMove93), (EN.Certificate.SharedKeys.v12105, maskMove80), (EN.Certificate.SharedKeys.v12226, maskMove81), (EN.Certificate.SharedKeys.v09951, maskMove100), (EN.Certificate.SharedKeys.v12715, maskMove95), (EN.Certificate.SharedKeys.v11051, maskMove84), (EN.Certificate.SharedKeys.v13447, maskMove85), (EN.Certificate.SharedKeys.v13601, maskMove101), (EN.Certificate.SharedKeys.v13804, maskMove97), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-208079) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02247, maskMove73), (EN.Certificate.SharedKeys.v05824, maskMove102), (EN.Certificate.SharedKeys.v06769, maskMove92), (EN.Certificate.SharedKeys.v08806, maskMove99), (EN.Certificate.SharedKeys.v09300, maskMove93), (EN.Certificate.SharedKeys.v08892, maskMove78), (EN.Certificate.SharedKeys.v09350, maskMove79), (EN.Certificate.SharedKeys.v12105, maskMove80), (EN.Certificate.SharedKeys.v12226, maskMove81), (EN.Certificate.SharedKeys.v12748, maskMove103), (EN.Certificate.SharedKeys.v13006, maskMove96), (EN.Certificate.SharedKeys.v13601, maskMove101), (EN.Certificate.SharedKeys.v13804, maskMove97), (EN.Certificate.SharedKeys.v13621, maskMove86), (EN.Certificate.SharedKeys.v13824, maskMove87), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-686743) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02246, maskMove73), (EN.Certificate.SharedKeys.v08647, maskMove104), (EN.Certificate.SharedKeys.v12437, maskMove94), (EN.Certificate.SharedKeys.v09951, maskMove100), (EN.Certificate.SharedKeys.v12715, maskMove95), (EN.Certificate.SharedKeys.v10015, maskMove82), (EN.Certificate.SharedKeys.v12741, maskMove83), (EN.Certificate.SharedKeys.v11051, maskMove84), (EN.Certificate.SharedKeys.v13447, maskMove85), (EN.Certificate.SharedKeys.v12748, maskMove103), (EN.Certificate.SharedKeys.v13006, maskMove96), (EN.Certificate.SharedKeys.v13601, maskMove101), (EN.Certificate.SharedKeys.v13804, maskMove97), (EN.Certificate.SharedKeys.v13621, maskMove86), (EN.Certificate.SharedKeys.v13824, maskMove87), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-903889) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01674, maskMove70), (EN.Certificate.SharedKeys.v04200, maskMove105), (EN.Certificate.SharedKeys.v04438, maskMove106), (EN.Certificate.SharedKeys.v05799, maskMove107), (EN.Certificate.SharedKeys.v06968, maskMove108), (EN.Certificate.SharedKeys.v05813, maskMove109), (EN.Certificate.SharedKeys.v06996, maskMove110), (EN.Certificate.SharedKeys.v08525, maskMove111), (EN.Certificate.SharedKeys.v09470, maskMove112), (EN.Certificate.SharedKeys.v07386, maskMove113), (EN.Certificate.SharedKeys.v08042, maskMove114), (EN.Certificate.SharedKeys.v10179, maskMove115), (EN.Certificate.SharedKeys.v10892, maskMove116), (EN.Certificate.SharedKeys.v10207, maskMove117), (EN.Certificate.SharedKeys.v10920, maskMove118), (EN.Certificate.SharedKeys.v11470, maskMove119), (EN.Certificate.SharedKeys.v11752, maskMove120)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (307021) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01662, maskMove70), (EN.Certificate.SharedKeys.v05407, maskMove121), (EN.Certificate.SharedKeys.v05813, maskMove109), (EN.Certificate.SharedKeys.v06638, maskMove122), (EN.Certificate.SharedKeys.v06996, maskMove110), (EN.Certificate.SharedKeys.v08442, maskMove123), (EN.Certificate.SharedKeys.v08525, maskMove111), (EN.Certificate.SharedKeys.v09320, maskMove124), (EN.Certificate.SharedKeys.v09470, maskMove112), (EN.Certificate.SharedKeys.v10012, maskMove125), (EN.Certificate.SharedKeys.v10207, maskMove117), (EN.Certificate.SharedKeys.v10687, maskMove126), (EN.Certificate.SharedKeys.v10920, maskMove118), (EN.Certificate.SharedKeys.v11245, maskMove127), (EN.Certificate.SharedKeys.v11470, maskMove119), (EN.Certificate.SharedKeys.v11597, maskMove128), (EN.Certificate.SharedKeys.v11752, maskMove120)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (234689) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01669, maskMove70), (EN.Certificate.SharedKeys.v04275, maskMove129), (EN.Certificate.SharedKeys.v04438, maskMove106), (EN.Certificate.SharedKeys.v06587, maskMove130), (EN.Certificate.SharedKeys.v06968, maskMove108), (EN.Certificate.SharedKeys.v06638, maskMove122), (EN.Certificate.SharedKeys.v06996, maskMove110), (EN.Certificate.SharedKeys.v09320, maskMove124), (EN.Certificate.SharedKeys.v09470, maskMove112), (EN.Certificate.SharedKeys.v07679, maskMove131), (EN.Certificate.SharedKeys.v08042, maskMove114), (EN.Certificate.SharedKeys.v10657, maskMove132), (EN.Certificate.SharedKeys.v10892, maskMove116), (EN.Certificate.SharedKeys.v10687, maskMove126), (EN.Certificate.SharedKeys.v10920, maskMove118), (EN.Certificate.SharedKeys.v11597, maskMove128), (EN.Certificate.SharedKeys.v11752, maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-615353) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01665, maskMove70), (EN.Certificate.SharedKeys.v05370, maskMove133), (EN.Certificate.SharedKeys.v05799, maskMove107), (EN.Certificate.SharedKeys.v06587, maskMove130), (EN.Certificate.SharedKeys.v06968, maskMove108), (EN.Certificate.SharedKeys.v08442, maskMove123), (EN.Certificate.SharedKeys.v08525, maskMove111), (EN.Certificate.SharedKeys.v09320, maskMove124), (EN.Certificate.SharedKeys.v09470, maskMove112), (EN.Certificate.SharedKeys.v09982, maskMove134), (EN.Certificate.SharedKeys.v10179, maskMove115), (EN.Certificate.SharedKeys.v10657, maskMove132), (EN.Certificate.SharedKeys.v10892, maskMove116), (EN.Certificate.SharedKeys.v11245, maskMove127), (EN.Certificate.SharedKeys.v11470, maskMove119), (EN.Certificate.SharedKeys.v11597, maskMove128), (EN.Certificate.SharedKeys.v11752, maskMove120)]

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

end EN.Certificate.ReplayDegreeRows.Rows05648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05664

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
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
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
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1707383
  destination := 44539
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
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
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
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[5, 4, 2, 1, 0, 3], #[4, 3, 2, 5, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2988
  destination := 1881
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 17068
  destination := 700
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19116
  destination := 956
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2732
  destination := 700
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 657788
  destination := 43821
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 658812
  destination := 43894
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 674172
  destination := 43894
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 675196
  destination := 44025
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1182076
  destination := 44342
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1183100
  destination := 44406
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1575292
  destination := 44342
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1576316
  destination := 44473
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1591676
  destination := 44406
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1592700
  destination := 44537
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1706364
  destination := 44857
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1707388
  destination := 44859
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1722748
  destination := 44859
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1723772
  destination := 44863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove146 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove147 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove148 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove149 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove150 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove151 : CheckedMaskMove where
  level := 5
  source := 658780
  destination := 43892
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove152 : CheckedMaskMove where
  level := 5
  source := 675164
  destination := 44024
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove153 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove154 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove155 : CheckedMaskMove where
  level := 5
  source := 1183068
  destination := 44404
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove156 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove157 : CheckedMaskMove where
  level := 5
  source := 1576284
  destination := 44472
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove158 : CheckedMaskMove where
  level := 5
  source := 1592668
  destination := 44536
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove159 : CheckedMaskMove where
  level := 5
  source := 1707356
  destination := 44858
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove160 : CheckedMaskMove where
  level := 5
  source := 1723740
  destination := 44862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove161 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove162 : CheckedMaskMove where
  level := 5
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove163 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove164 : CheckedMaskMove where
  level := 5
  source := 674140
  destination := 43892
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove165 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove167 : CheckedMaskMove where
  level := 5
  source := 1591644
  destination := 44404
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove168 : CheckedMaskMove where
  level := 5
  source := 1722716
  destination := 44858
  witness := ⟨#[1, 3, 2, 5, 4, 6, 0], #[6, 0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove169 : CheckedMaskMove where
  level := 5
  source := 133468
  destination := 6825
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove170 : CheckedMaskMove where
  level := 5
  source := 657756
  destination := 42218
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove171 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove172 : CheckedMaskMove where
  level := 5
  source := 1706332
  destination := 44856
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-497619) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01661, maskMove0), (EN.Certificate.SharedKeys.v07190, maskMove1), (EN.Certificate.SharedKeys.v07386, maskMove2), (EN.Certificate.SharedKeys.v07679, maskMove3), (EN.Certificate.SharedKeys.v08042, maskMove4), (EN.Certificate.SharedKeys.v09982, maskMove5), (EN.Certificate.SharedKeys.v10179, maskMove6), (EN.Certificate.SharedKeys.v10657, maskMove7), (EN.Certificate.SharedKeys.v10892, maskMove8), (EN.Certificate.SharedKeys.v10012, maskMove9), (EN.Certificate.SharedKeys.v10207, maskMove10), (EN.Certificate.SharedKeys.v10687, maskMove11), (EN.Certificate.SharedKeys.v10920, maskMove12), (EN.Certificate.SharedKeys.v11245, maskMove13), (EN.Certificate.SharedKeys.v11470, maskMove14), (EN.Certificate.SharedKeys.v11597, maskMove15), (EN.Certificate.SharedKeys.v11752, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-65219) 8388608, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05408, maskMove17), (EN.Certificate.SharedKeys.v16332, maskMove18), (EN.Certificate.SharedKeys.v17013, maskMove19), (EN.Certificate.SharedKeys.v17107, maskMove20), (EN.Certificate.SharedKeys.v18611, maskMove21), (EN.Certificate.SharedKeys.v18197, maskMove22), (EN.Certificate.SharedKeys.v18918, maskMove23), (EN.Certificate.SharedKeys.v22024, maskMove24), (EN.Certificate.SharedKeys.v22652, maskMove25), (EN.Certificate.SharedKeys.v18337, maskMove26), (EN.Certificate.SharedKeys.v22316, maskMove27), (EN.Certificate.SharedKeys.v19255, maskMove28), (EN.Certificate.SharedKeys.v22878, maskMove29), (EN.Certificate.SharedKeys.v25725, maskMove30), (EN.Certificate.SharedKeys.v25957, maskMove31), (EN.Certificate.SharedKeys.v26279, maskMove32), (EN.Certificate.SharedKeys.v26982, maskMove33), (EN.Certificate.SharedKeys.v24209, maskMove34), (EN.Certificate.SharedKeys.v24266, maskMove35), (EN.Certificate.SharedKeys.v24850, maskMove36), (EN.Certificate.SharedKeys.v26495, maskMove37), (EN.Certificate.SharedKeys.v26596, maskMove38), (EN.Certificate.SharedKeys.v26717, maskMove39), (EN.Certificate.SharedKeys.v28255, maskMove40), (EN.Certificate.SharedKeys.v29002, maskMove41), (EN.Certificate.SharedKeys.v27607, maskMove42), (EN.Certificate.SharedKeys.v28430, maskMove43), (EN.Certificate.SharedKeys.v27931, maskMove44), (EN.Certificate.SharedKeys.v29080, maskMove45), (EN.Certificate.SharedKeys.v29202, maskMove46), (EN.Certificate.SharedKeys.v29346, maskMove47), (EN.Certificate.SharedKeys.v29490, maskMove48), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-366299) 33554432, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05407, maskMove17), (EN.Certificate.SharedKeys.v16465, maskMove50), (EN.Certificate.SharedKeys.v17013, maskMove19), (EN.Certificate.SharedKeys.v18429, maskMove51), (EN.Certificate.SharedKeys.v18611, maskMove21), (EN.Certificate.SharedKeys.v18509, maskMove52), (EN.Certificate.SharedKeys.v18918, maskMove23), (EN.Certificate.SharedKeys.v22574, maskMove53), (EN.Certificate.SharedKeys.v22652, maskMove25), (EN.Certificate.SharedKeys.v22138, maskMove54), (EN.Certificate.SharedKeys.v22316, maskMove27), (EN.Certificate.SharedKeys.v22799, maskMove55), (EN.Certificate.SharedKeys.v22878, maskMove29), (EN.Certificate.SharedKeys.v25919, maskMove56), (EN.Certificate.SharedKeys.v25957, maskMove31), (EN.Certificate.SharedKeys.v26904, maskMove57), (EN.Certificate.SharedKeys.v26982, maskMove33), (EN.Certificate.SharedKeys.v22270, maskMove58), (EN.Certificate.SharedKeys.v24266, maskMove35), (EN.Certificate.SharedKeys.v25835, maskMove59), (EN.Certificate.SharedKeys.v26495, maskMove37), (EN.Certificate.SharedKeys.v26158, maskMove60), (EN.Certificate.SharedKeys.v26717, maskMove39), (EN.Certificate.SharedKeys.v28956, maskMove61), (EN.Certificate.SharedKeys.v29002, maskMove41), (EN.Certificate.SharedKeys.v28364, maskMove62), (EN.Certificate.SharedKeys.v28430, maskMove43), (EN.Certificate.SharedKeys.v29037, maskMove63), (EN.Certificate.SharedKeys.v29080, maskMove45), (EN.Certificate.SharedKeys.v29268, maskMove64), (EN.Certificate.SharedKeys.v29346, maskMove47), (EN.Certificate.SharedKeys.v29568, maskMove65), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (4055) 524288, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05406, maskMove17), (EN.Certificate.SharedKeys.v16887, maskMove66), (EN.Certificate.SharedKeys.v17107, maskMove20), (EN.Certificate.SharedKeys.v18429, maskMove51), (EN.Certificate.SharedKeys.v18611, maskMove21), (EN.Certificate.SharedKeys.v21897, maskMove67), (EN.Certificate.SharedKeys.v22024, maskMove24), (EN.Certificate.SharedKeys.v22574, maskMove53), (EN.Certificate.SharedKeys.v22652, maskMove25), (EN.Certificate.SharedKeys.v19092, maskMove68), (EN.Certificate.SharedKeys.v19255, maskMove28), (EN.Certificate.SharedKeys.v22799, maskMove55), (EN.Certificate.SharedKeys.v22878, maskMove29), (EN.Certificate.SharedKeys.v26213, maskMove69), (EN.Certificate.SharedKeys.v26279, maskMove32), (EN.Certificate.SharedKeys.v26904, maskMove57), (EN.Certificate.SharedKeys.v26982, maskMove33), (EN.Certificate.SharedKeys.v24668, maskMove70), (EN.Certificate.SharedKeys.v24850, maskMove36), (EN.Certificate.SharedKeys.v25835, maskMove59), (EN.Certificate.SharedKeys.v26495, maskMove37), (EN.Certificate.SharedKeys.v28189, maskMove71), (EN.Certificate.SharedKeys.v28255, maskMove40), (EN.Certificate.SharedKeys.v28956, maskMove61), (EN.Certificate.SharedKeys.v29002, maskMove41), (EN.Certificate.SharedKeys.v27865, maskMove72), (EN.Certificate.SharedKeys.v27931, maskMove44), (EN.Certificate.SharedKeys.v29037, maskMove63), (EN.Certificate.SharedKeys.v29080, maskMove45), (EN.Certificate.SharedKeys.v29412, maskMove73), (EN.Certificate.SharedKeys.v29490, maskMove48), (EN.Certificate.SharedKeys.v29568, maskMove65), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-26837) 16777216, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05405, maskMove17), (EN.Certificate.SharedKeys.v17957, maskMove74), (EN.Certificate.SharedKeys.v18197, maskMove22), (EN.Certificate.SharedKeys.v18509, maskMove52), (EN.Certificate.SharedKeys.v18918, maskMove23), (EN.Certificate.SharedKeys.v21897, maskMove67), (EN.Certificate.SharedKeys.v22024, maskMove24), (EN.Certificate.SharedKeys.v22574, maskMove53), (EN.Certificate.SharedKeys.v22652, maskMove25), (EN.Certificate.SharedKeys.v25686, maskMove75), (EN.Certificate.SharedKeys.v25725, maskMove30), (EN.Certificate.SharedKeys.v25919, maskMove56), (EN.Certificate.SharedKeys.v25957, maskMove31), (EN.Certificate.SharedKeys.v26213, maskMove69), (EN.Certificate.SharedKeys.v26279, maskMove32), (EN.Certificate.SharedKeys.v26904, maskMove57), (EN.Certificate.SharedKeys.v26982, maskMove33), (EN.Certificate.SharedKeys.v26024, maskMove76), (EN.Certificate.SharedKeys.v26596, maskMove38), (EN.Certificate.SharedKeys.v26158, maskMove60), (EN.Certificate.SharedKeys.v26717, maskMove39), (EN.Certificate.SharedKeys.v28189, maskMove71), (EN.Certificate.SharedKeys.v28255, maskMove40), (EN.Certificate.SharedKeys.v28956, maskMove61), (EN.Certificate.SharedKeys.v29002, maskMove41), (EN.Certificate.SharedKeys.v29136, maskMove77), (EN.Certificate.SharedKeys.v29202, maskMove46), (EN.Certificate.SharedKeys.v29268, maskMove64), (EN.Certificate.SharedKeys.v29346, maskMove47), (EN.Certificate.SharedKeys.v29412, maskMove73), (EN.Certificate.SharedKeys.v29490, maskMove48), (EN.Certificate.SharedKeys.v29568, maskMove65), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (853773) 67108864, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05404, maskMove17), (EN.Certificate.SharedKeys.v18154, maskMove78), (EN.Certificate.SharedKeys.v18337, maskMove26), (EN.Certificate.SharedKeys.v22138, maskMove54), (EN.Certificate.SharedKeys.v22316, maskMove27), (EN.Certificate.SharedKeys.v19092, maskMove68), (EN.Certificate.SharedKeys.v19255, maskMove28), (EN.Certificate.SharedKeys.v22799, maskMove55), (EN.Certificate.SharedKeys.v22878, maskMove29), (EN.Certificate.SharedKeys.v25686, maskMove75), (EN.Certificate.SharedKeys.v25725, maskMove30), (EN.Certificate.SharedKeys.v25919, maskMove56), (EN.Certificate.SharedKeys.v25957, maskMove31), (EN.Certificate.SharedKeys.v26213, maskMove69), (EN.Certificate.SharedKeys.v26279, maskMove32), (EN.Certificate.SharedKeys.v26904, maskMove57), (EN.Certificate.SharedKeys.v26982, maskMove33), (EN.Certificate.SharedKeys.v27552, maskMove79), (EN.Certificate.SharedKeys.v27607, maskMove42), (EN.Certificate.SharedKeys.v28364, maskMove62), (EN.Certificate.SharedKeys.v28430, maskMove43), (EN.Certificate.SharedKeys.v27865, maskMove72), (EN.Certificate.SharedKeys.v27931, maskMove44), (EN.Certificate.SharedKeys.v29037, maskMove63), (EN.Certificate.SharedKeys.v29080, maskMove45), (EN.Certificate.SharedKeys.v29136, maskMove77), (EN.Certificate.SharedKeys.v29202, maskMove46), (EN.Certificate.SharedKeys.v29268, maskMove64), (EN.Certificate.SharedKeys.v29346, maskMove47), (EN.Certificate.SharedKeys.v29412, maskMove73), (EN.Certificate.SharedKeys.v29490, maskMove48), (EN.Certificate.SharedKeys.v29568, maskMove65), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-458075) 67108864, #[(⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05403, maskMove17), (EN.Certificate.SharedKeys.v21857, maskMove80), (EN.Certificate.SharedKeys.v24209, maskMove34), (EN.Certificate.SharedKeys.v22270, maskMove58), (EN.Certificate.SharedKeys.v24266, maskMove35), (EN.Certificate.SharedKeys.v24668, maskMove70), (EN.Certificate.SharedKeys.v24850, maskMove36), (EN.Certificate.SharedKeys.v25835, maskMove59), (EN.Certificate.SharedKeys.v26495, maskMove37), (EN.Certificate.SharedKeys.v26024, maskMove76), (EN.Certificate.SharedKeys.v26596, maskMove38), (EN.Certificate.SharedKeys.v26158, maskMove60), (EN.Certificate.SharedKeys.v26717, maskMove39), (EN.Certificate.SharedKeys.v28189, maskMove71), (EN.Certificate.SharedKeys.v28255, maskMove40), (EN.Certificate.SharedKeys.v28956, maskMove61), (EN.Certificate.SharedKeys.v29002, maskMove41), (EN.Certificate.SharedKeys.v27552, maskMove79), (EN.Certificate.SharedKeys.v27607, maskMove42), (EN.Certificate.SharedKeys.v28364, maskMove62), (EN.Certificate.SharedKeys.v28430, maskMove43), (EN.Certificate.SharedKeys.v27865, maskMove72), (EN.Certificate.SharedKeys.v27931, maskMove44), (EN.Certificate.SharedKeys.v29037, maskMove63), (EN.Certificate.SharedKeys.v29080, maskMove45), (EN.Certificate.SharedKeys.v29136, maskMove77), (EN.Certificate.SharedKeys.v29202, maskMove46), (EN.Certificate.SharedKeys.v29268, maskMove64), (EN.Certificate.SharedKeys.v29346, maskMove47), (EN.Certificate.SharedKeys.v29412, maskMove73), (EN.Certificate.SharedKeys.v29490, maskMove48), (EN.Certificate.SharedKeys.v29568, maskMove65), (EN.Certificate.SharedKeys.v29659, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5866697) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02518, maskMove81), (EN.Certificate.SharedKeys.v05415, maskMove82), (EN.Certificate.SharedKeys.v09512, maskMove83), (EN.Certificate.SharedKeys.v07569, maskMove84), (EN.Certificate.SharedKeys.v10357, maskMove85), (EN.Certificate.SharedKeys.v09540, maskMove86), (EN.Certificate.SharedKeys.v12749, maskMove87), (EN.Certificate.SharedKeys.v12801, maskMove88), (EN.Certificate.SharedKeys.v13521, maskMove89), (EN.Certificate.SharedKeys.v07600, maskMove90), (EN.Certificate.SharedKeys.v12752, maskMove91), (EN.Certificate.SharedKeys.v10313, maskMove92), (EN.Certificate.SharedKeys.v13525, maskMove93), (EN.Certificate.SharedKeys.v10404, maskMove94), (EN.Certificate.SharedKeys.v13620, maskMove95), (EN.Certificate.SharedKeys.v13572, maskMove96), (EN.Certificate.SharedKeys.v14636, maskMove97)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1513527) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02523, maskMove81), (EN.Certificate.SharedKeys.v05469, maskMove98), (EN.Certificate.SharedKeys.v07566, maskMove99), (EN.Certificate.SharedKeys.v09603, maskMove100), (EN.Certificate.SharedKeys.v10309, maskMove101), (EN.Certificate.SharedKeys.v07569, maskMove84), (EN.Certificate.SharedKeys.v10357, maskMove85), (EN.Certificate.SharedKeys.v12801, maskMove88), (EN.Certificate.SharedKeys.v13521, maskMove89), (EN.Certificate.SharedKeys.v09604, maskMove102), (EN.Certificate.SharedKeys.v12797, maskMove103), (EN.Certificate.SharedKeys.v12819, maskMove104), (EN.Certificate.SharedKeys.v13567, maskMove105), (EN.Certificate.SharedKeys.v10313, maskMove92), (EN.Certificate.SharedKeys.v13525, maskMove93), (EN.Certificate.SharedKeys.v13572, maskMove96), (EN.Certificate.SharedKeys.v14636, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (5826033) 67108864, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02517, maskMove81), (EN.Certificate.SharedKeys.v05483, maskMove106), (EN.Certificate.SharedKeys.v09536, maskMove107), (EN.Certificate.SharedKeys.v09604, maskMove102), (EN.Certificate.SharedKeys.v12797, maskMove103), (EN.Certificate.SharedKeys.v07625, maskMove108), (EN.Certificate.SharedKeys.v10400, maskMove109), (EN.Certificate.SharedKeys.v12819, maskMove104), (EN.Certificate.SharedKeys.v13567, maskMove105), (EN.Certificate.SharedKeys.v07600, maskMove90), (EN.Certificate.SharedKeys.v12752, maskMove91), (EN.Certificate.SharedKeys.v10313, maskMove92), (EN.Certificate.SharedKeys.v13525, maskMove93), (EN.Certificate.SharedKeys.v10404, maskMove94), (EN.Certificate.SharedKeys.v13620, maskMove95), (EN.Certificate.SharedKeys.v13572, maskMove96), (EN.Certificate.SharedKeys.v14636, maskMove97)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3942811) 33554432, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02525, maskMove81), (EN.Certificate.SharedKeys.v05412, maskMove110), (EN.Certificate.SharedKeys.v07566, maskMove99), (EN.Certificate.SharedKeys.v07596, maskMove111), (EN.Certificate.SharedKeys.v10309, maskMove101), (EN.Certificate.SharedKeys.v09512, maskMove83), (EN.Certificate.SharedKeys.v10357, maskMove85), (EN.Certificate.SharedKeys.v12749, maskMove87), (EN.Certificate.SharedKeys.v13521, maskMove89), (EN.Certificate.SharedKeys.v09536, maskMove107), (EN.Certificate.SharedKeys.v12797, maskMove103), (EN.Certificate.SharedKeys.v10400, maskMove109), (EN.Certificate.SharedKeys.v13567, maskMove105), (EN.Certificate.SharedKeys.v12752, maskMove91), (EN.Certificate.SharedKeys.v13525, maskMove93), (EN.Certificate.SharedKeys.v13620, maskMove95), (EN.Certificate.SharedKeys.v14636, maskMove97)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3761) 8388608, #[(⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02520, maskMove81), (EN.Certificate.SharedKeys.v05480, maskMove112), (EN.Certificate.SharedKeys.v07596, maskMove111), (EN.Certificate.SharedKeys.v09603, maskMove100), (EN.Certificate.SharedKeys.v10309, maskMove101), (EN.Certificate.SharedKeys.v09540, maskMove86), (EN.Certificate.SharedKeys.v12749, maskMove87), (EN.Certificate.SharedKeys.v12801, maskMove88), (EN.Certificate.SharedKeys.v13521, maskMove89), (EN.Certificate.SharedKeys.v07625, maskMove108), (EN.Certificate.SharedKeys.v10400, maskMove109), (EN.Certificate.SharedKeys.v12819, maskMove104), (EN.Certificate.SharedKeys.v13567, maskMove105), (EN.Certificate.SharedKeys.v10404, maskMove94), (EN.Certificate.SharedKeys.v13620, maskMove95), (EN.Certificate.SharedKeys.v13572, maskMove96), (EN.Certificate.SharedKeys.v14636, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-278799) 8388608, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05415, maskMove110), (EN.Certificate.SharedKeys.v16333, maskMove113), (EN.Certificate.SharedKeys.v17111, maskMove114), (EN.Certificate.SharedKeys.v17117, maskMove115), (EN.Certificate.SharedKeys.v18715, maskMove116), (EN.Certificate.SharedKeys.v18216, maskMove117), (EN.Certificate.SharedKeys.v19098, maskMove118), (EN.Certificate.SharedKeys.v22326, maskMove119), (EN.Certificate.SharedKeys.v22965, maskMove120), (EN.Certificate.SharedKeys.v18224, maskMove121), (EN.Certificate.SharedKeys.v22335, maskMove122), (EN.Certificate.SharedKeys.v19115, maskMove123), (EN.Certificate.SharedKeys.v22974, maskMove124), (EN.Certificate.SharedKeys.v25668, maskMove125), (EN.Certificate.SharedKeys.v26171, maskMove126), (EN.Certificate.SharedKeys.v26180, maskMove127), (EN.Certificate.SharedKeys.v27021, maskMove128), (EN.Certificate.SharedKeys.v24549, maskMove129), (EN.Certificate.SharedKeys.v24895, maskMove130), (EN.Certificate.SharedKeys.v24910, maskMove131), (EN.Certificate.SharedKeys.v27309, maskMove132), (EN.Certificate.SharedKeys.v27519, maskMove133), (EN.Certificate.SharedKeys.v27823, maskMove134), (EN.Certificate.SharedKeys.v28488, maskMove135), (EN.Certificate.SharedKeys.v29148, maskMove136), (EN.Certificate.SharedKeys.v27534, maskMove137), (EN.Certificate.SharedKeys.v28497, maskMove138), (EN.Certificate.SharedKeys.v27840, maskMove139), (EN.Certificate.SharedKeys.v29158, maskMove140), (EN.Certificate.SharedKeys.v29682, maskMove141), (EN.Certificate.SharedKeys.v29799, maskMove142), (EN.Certificate.SharedKeys.v29805, maskMove143), (EN.Certificate.SharedKeys.v29891, maskMove144)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-958899) 67108864, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05414, maskMove110), (EN.Certificate.SharedKeys.v16896, maskMove145), (EN.Certificate.SharedKeys.v17111, maskMove114), (EN.Certificate.SharedKeys.v18612, maskMove146), (EN.Certificate.SharedKeys.v18715, maskMove116), (EN.Certificate.SharedKeys.v18962, maskMove147), (EN.Certificate.SharedKeys.v19098, maskMove118), (EN.Certificate.SharedKeys.v22885, maskMove148), (EN.Certificate.SharedKeys.v22965, maskMove120), (EN.Certificate.SharedKeys.v22153, maskMove149), (EN.Certificate.SharedKeys.v22335, maskMove122), (EN.Certificate.SharedKeys.v22892, maskMove150), (EN.Certificate.SharedKeys.v22974, maskMove124), (EN.Certificate.SharedKeys.v26061, maskMove151), (EN.Certificate.SharedKeys.v26171, maskMove126), (EN.Certificate.SharedKeys.v26983, maskMove152), (EN.Certificate.SharedKeys.v27021, maskMove128), (EN.Certificate.SharedKeys.v24856, maskMove153), (EN.Certificate.SharedKeys.v24895, maskMove130), (EN.Certificate.SharedKeys.v27290, maskMove154), (EN.Certificate.SharedKeys.v27309, maskMove132), (EN.Certificate.SharedKeys.v27757, maskMove155), (EN.Certificate.SharedKeys.v27823, maskMove134), (EN.Certificate.SharedKeys.v29082, maskMove156), (EN.Certificate.SharedKeys.v29148, maskMove136), (EN.Certificate.SharedKeys.v28442, maskMove157), (EN.Certificate.SharedKeys.v28497, maskMove138), (EN.Certificate.SharedKeys.v29092, maskMove158), (EN.Certificate.SharedKeys.v29158, maskMove140), (EN.Certificate.SharedKeys.v29733, maskMove159), (EN.Certificate.SharedKeys.v29799, maskMove142), (EN.Certificate.SharedKeys.v29845, maskMove160), (EN.Certificate.SharedKeys.v29891, maskMove144)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1601975) 33554432, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05413, maskMove110), (EN.Certificate.SharedKeys.v16903, maskMove161), (EN.Certificate.SharedKeys.v17117, maskMove115), (EN.Certificate.SharedKeys.v18612, maskMove146), (EN.Certificate.SharedKeys.v18715, maskMove116), (EN.Certificate.SharedKeys.v22145, maskMove162), (EN.Certificate.SharedKeys.v22326, maskMove119), (EN.Certificate.SharedKeys.v22885, maskMove148), (EN.Certificate.SharedKeys.v22965, maskMove120), (EN.Certificate.SharedKeys.v18968, maskMove163), (EN.Certificate.SharedKeys.v19115, maskMove123), (EN.Certificate.SharedKeys.v22892, maskMove150), (EN.Certificate.SharedKeys.v22974, maskMove124), (EN.Certificate.SharedKeys.v26070, maskMove164), (EN.Certificate.SharedKeys.v26180, maskMove127), (EN.Certificate.SharedKeys.v26983, maskMove152), (EN.Certificate.SharedKeys.v27021, maskMove128), (EN.Certificate.SharedKeys.v24864, maskMove165), (EN.Certificate.SharedKeys.v24910, maskMove131), (EN.Certificate.SharedKeys.v27290, maskMove154), (EN.Certificate.SharedKeys.v27309, maskMove132), (EN.Certificate.SharedKeys.v28433, maskMove166), (EN.Certificate.SharedKeys.v28488, maskMove135), (EN.Certificate.SharedKeys.v29082, maskMove156), (EN.Certificate.SharedKeys.v29148, maskMove136), (EN.Certificate.SharedKeys.v27773, maskMove167), (EN.Certificate.SharedKeys.v27840, maskMove139), (EN.Certificate.SharedKeys.v29092, maskMove158), (EN.Certificate.SharedKeys.v29158, maskMove140), (EN.Certificate.SharedKeys.v29739, maskMove168), (EN.Certificate.SharedKeys.v29805, maskMove143), (EN.Certificate.SharedKeys.v29845, maskMove160), (EN.Certificate.SharedKeys.v29891, maskMove144)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3578971) 67108864, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05412, maskMove110), (EN.Certificate.SharedKeys.v17975, maskMove169), (EN.Certificate.SharedKeys.v18216, maskMove117), (EN.Certificate.SharedKeys.v18962, maskMove147), (EN.Certificate.SharedKeys.v19098, maskMove118), (EN.Certificate.SharedKeys.v22145, maskMove162), (EN.Certificate.SharedKeys.v22326, maskMove119), (EN.Certificate.SharedKeys.v22885, maskMove148), (EN.Certificate.SharedKeys.v22965, maskMove120), (EN.Certificate.SharedKeys.v24627, maskMove170), (EN.Certificate.SharedKeys.v25668, maskMove125), (EN.Certificate.SharedKeys.v26061, maskMove151), (EN.Certificate.SharedKeys.v26171, maskMove126), (EN.Certificate.SharedKeys.v26070, maskMove164), (EN.Certificate.SharedKeys.v26180, maskMove127), (EN.Certificate.SharedKeys.v26983, maskMove152), (EN.Certificate.SharedKeys.v27021, maskMove128), (EN.Certificate.SharedKeys.v27444, maskMove171), (EN.Certificate.SharedKeys.v27519, maskMove133), (EN.Certificate.SharedKeys.v27757, maskMove155), (EN.Certificate.SharedKeys.v27823, maskMove134), (EN.Certificate.SharedKeys.v28433, maskMove166), (EN.Certificate.SharedKeys.v28488, maskMove135), (EN.Certificate.SharedKeys.v29082, maskMove156), (EN.Certificate.SharedKeys.v29148, maskMove136), (EN.Certificate.SharedKeys.v29660, maskMove172), (EN.Certificate.SharedKeys.v29682, maskMove141), (EN.Certificate.SharedKeys.v29733, maskMove159), (EN.Certificate.SharedKeys.v29799, maskMove142), (EN.Certificate.SharedKeys.v29739, maskMove168), (EN.Certificate.SharedKeys.v29805, maskMove143), (EN.Certificate.SharedKeys.v29845, maskMove160), (EN.Certificate.SharedKeys.v29891, maskMove144)]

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

end EN.Certificate.ReplayDegreeRows.Rows05664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05680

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
  source := 526684
  destination := 6825
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526716
  destination := 6841
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527708
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527740
  destination := 39548
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543068
  destination := 7090
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543100
  destination := 7094
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544092
  destination := 39672
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544124
  destination := 39674
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  level := 5
  source := 1050972
  destination := 42100
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051004
  destination := 42108
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052028
  destination := 42234
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067388
  destination := 42234
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068412
  destination := 44281
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1198428
  destination := 44472
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198460
  destination := 44473
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199452
  destination := 44536
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199484
  destination := 44537
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 2748
  destination := 956
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 3004
  destination := 1916
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10940
  destination := 5948
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11196
  destination := 6010
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 17084
  destination := 1881
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17340
  destination := 5948
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 19132
  destination := 1916
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19388
  destination := 6010
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25276
  destination := 5948
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25532
  destination := 6010
  witness := ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27324
  destination := 6010
  witness := ⟨#[4, 5, 1, 3, 0, 2], #[4, 2, 5, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27580
  destination := 7071
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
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
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11180
  destination := 5948
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17324
  destination := 1881
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19372
  destination := 5948
  witness := ⟨#[5, 3, 2, 1, 0, 4], #[4, 3, 2, 1, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25516
  destination := 1916
  witness := ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27564
  destination := 6010
  witness := ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 8876
  destination := 700
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10924
  destination := 1881
  witness := ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25260
  destination := 956
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27308
  destination := 1916
  witness := ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 2428
  destination := 2428
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 3452
  destination := 2940
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18812
  destination := 2940
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 19836
  destination := 6908
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133500
  destination := 6841
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134524
  destination := 7094
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 149884
  destination := 39548
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150908
  destination := 39674
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 3420
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 19804
  destination := 6904
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 134492
  destination := 7090
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 150876
  destination := 39672
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 149852
  destination := 39540
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182044
  destination := 44340
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067356
  destination := 42232
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1051996
  destination := 42232
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068380
  destination := 44280
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 18780
  destination := 2924
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5054535) 67108864, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05411, maskMove0), (EN.Certificate.SharedKeys.v17979, maskMove1), (EN.Certificate.SharedKeys.v18224, maskMove2), (EN.Certificate.SharedKeys.v22153, maskMove3), (EN.Certificate.SharedKeys.v22335, maskMove4), (EN.Certificate.SharedKeys.v18968, maskMove5), (EN.Certificate.SharedKeys.v19115, maskMove6), (EN.Certificate.SharedKeys.v22892, maskMove7), (EN.Certificate.SharedKeys.v22974, maskMove8), (EN.Certificate.SharedKeys.v24627, maskMove9), (EN.Certificate.SharedKeys.v25668, maskMove10), (EN.Certificate.SharedKeys.v26061, maskMove11), (EN.Certificate.SharedKeys.v26171, maskMove12), (EN.Certificate.SharedKeys.v26070, maskMove13), (EN.Certificate.SharedKeys.v26180, maskMove14), (EN.Certificate.SharedKeys.v26983, maskMove15), (EN.Certificate.SharedKeys.v27021, maskMove16), (EN.Certificate.SharedKeys.v27456, maskMove17), (EN.Certificate.SharedKeys.v27534, maskMove18), (EN.Certificate.SharedKeys.v28442, maskMove19), (EN.Certificate.SharedKeys.v28497, maskMove20), (EN.Certificate.SharedKeys.v27773, maskMove21), (EN.Certificate.SharedKeys.v27840, maskMove22), (EN.Certificate.SharedKeys.v29092, maskMove23), (EN.Certificate.SharedKeys.v29158, maskMove24), (EN.Certificate.SharedKeys.v29660, maskMove25), (EN.Certificate.SharedKeys.v29682, maskMove26), (EN.Certificate.SharedKeys.v29733, maskMove27), (EN.Certificate.SharedKeys.v29799, maskMove28), (EN.Certificate.SharedKeys.v29739, maskMove29), (EN.Certificate.SharedKeys.v29805, maskMove30), (EN.Certificate.SharedKeys.v29845, maskMove31), (EN.Certificate.SharedKeys.v29891, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (537031) 33554432, #[(⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05410, maskMove0), (EN.Certificate.SharedKeys.v24467, maskMove33), (EN.Certificate.SharedKeys.v24549, maskMove34), (EN.Certificate.SharedKeys.v24856, maskMove35), (EN.Certificate.SharedKeys.v24895, maskMove36), (EN.Certificate.SharedKeys.v24864, maskMove37), (EN.Certificate.SharedKeys.v24910, maskMove38), (EN.Certificate.SharedKeys.v27290, maskMove39), (EN.Certificate.SharedKeys.v27309, maskMove40), (EN.Certificate.SharedKeys.v27444, maskMove41), (EN.Certificate.SharedKeys.v27519, maskMove42), (EN.Certificate.SharedKeys.v27757, maskMove43), (EN.Certificate.SharedKeys.v27823, maskMove44), (EN.Certificate.SharedKeys.v28433, maskMove45), (EN.Certificate.SharedKeys.v28488, maskMove46), (EN.Certificate.SharedKeys.v29082, maskMove47), (EN.Certificate.SharedKeys.v29148, maskMove48), (EN.Certificate.SharedKeys.v27456, maskMove17), (EN.Certificate.SharedKeys.v27534, maskMove18), (EN.Certificate.SharedKeys.v28442, maskMove19), (EN.Certificate.SharedKeys.v28497, maskMove20), (EN.Certificate.SharedKeys.v27773, maskMove21), (EN.Certificate.SharedKeys.v27840, maskMove22), (EN.Certificate.SharedKeys.v29092, maskMove23), (EN.Certificate.SharedKeys.v29158, maskMove24), (EN.Certificate.SharedKeys.v29660, maskMove25), (EN.Certificate.SharedKeys.v29682, maskMove26), (EN.Certificate.SharedKeys.v29733, maskMove27), (EN.Certificate.SharedKeys.v29799, maskMove28), (EN.Certificate.SharedKeys.v29739, maskMove29), (EN.Certificate.SharedKeys.v29805, maskMove30), (EN.Certificate.SharedKeys.v29845, maskMove31), (EN.Certificate.SharedKeys.v29891, maskMove32)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3356743) 33554432, #[(⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02538, maskMove49), (EN.Certificate.SharedKeys.v05420, maskMove0), (EN.Certificate.SharedKeys.v07576, maskMove50), (EN.Certificate.SharedKeys.v07576, maskMove51), (EN.Certificate.SharedKeys.v10318, maskMove52), (EN.Certificate.SharedKeys.v09519, maskMove53), (EN.Certificate.SharedKeys.v10371, maskMove54), (EN.Certificate.SharedKeys.v12765, maskMove55), (EN.Certificate.SharedKeys.v13532, maskMove56), (EN.Certificate.SharedKeys.v09519, maskMove57), (EN.Certificate.SharedKeys.v12765, maskMove58), (EN.Certificate.SharedKeys.v10371, maskMove59), (EN.Certificate.SharedKeys.v13532, maskMove60), (EN.Certificate.SharedKeys.v12783, maskMove61), (EN.Certificate.SharedKeys.v13561, maskMove62), (EN.Certificate.SharedKeys.v13561, maskMove63), (EN.Certificate.SharedKeys.v14642, maskMove64)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (3718631) 67108864, #[(⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02537, maskMove65), (EN.Certificate.SharedKeys.v05476, maskMove66), (EN.Certificate.SharedKeys.v07576, maskMove50), (EN.Certificate.SharedKeys.v09610, maskMove67), (EN.Certificate.SharedKeys.v10318, maskMove52), (EN.Certificate.SharedKeys.v07590, maskMove68), (EN.Certificate.SharedKeys.v10371, maskMove54), (EN.Certificate.SharedKeys.v12807, maskMove69), (EN.Certificate.SharedKeys.v13532, maskMove56), (EN.Certificate.SharedKeys.v09569, maskMove70), (EN.Certificate.SharedKeys.v12765, maskMove58), (EN.Certificate.SharedKeys.v12807, maskMove71), (EN.Certificate.SharedKeys.v13532, maskMove60), (EN.Certificate.SharedKeys.v10349, maskMove72), (EN.Certificate.SharedKeys.v13561, maskMove62), (EN.Certificate.SharedKeys.v13574, maskMove73), (EN.Certificate.SharedKeys.v14642, maskMove64)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (3718631) 67108864, #[(⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02537, maskMove65), (EN.Certificate.SharedKeys.v05476, maskMove66), (EN.Certificate.SharedKeys.v07576, maskMove50), (EN.Certificate.SharedKeys.v09610, maskMove67), (EN.Certificate.SharedKeys.v10318, maskMove52), (EN.Certificate.SharedKeys.v07590, maskMove68), (EN.Certificate.SharedKeys.v10371, maskMove54), (EN.Certificate.SharedKeys.v12807, maskMove69), (EN.Certificate.SharedKeys.v13532, maskMove56), (EN.Certificate.SharedKeys.v09569, maskMove70), (EN.Certificate.SharedKeys.v12765, maskMove58), (EN.Certificate.SharedKeys.v12807, maskMove71), (EN.Certificate.SharedKeys.v13532, maskMove60), (EN.Certificate.SharedKeys.v10349, maskMove72), (EN.Certificate.SharedKeys.v13561, maskMove62), (EN.Certificate.SharedKeys.v13574, maskMove73), (EN.Certificate.SharedKeys.v14642, maskMove64)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1721859) 33554432, #[(⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02536, maskMove65), (EN.Certificate.SharedKeys.v05445, maskMove74), (EN.Certificate.SharedKeys.v09519, maskMove53), (EN.Certificate.SharedKeys.v07590, maskMove68), (EN.Certificate.SharedKeys.v10371, maskMove54), (EN.Certificate.SharedKeys.v09569, maskMove75), (EN.Certificate.SharedKeys.v12765, maskMove55), (EN.Certificate.SharedKeys.v12807, maskMove69), (EN.Certificate.SharedKeys.v13532, maskMove56), (EN.Certificate.SharedKeys.v07609, maskMove76), (EN.Certificate.SharedKeys.v12783, maskMove61), (EN.Certificate.SharedKeys.v10349, maskMove72), (EN.Certificate.SharedKeys.v13561, maskMove62), (EN.Certificate.SharedKeys.v10349, maskMove77), (EN.Certificate.SharedKeys.v13561, maskMove63), (EN.Certificate.SharedKeys.v13574, maskMove73), (EN.Certificate.SharedKeys.v14642, maskMove64)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1721859) 33554432, #[(⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02536, maskMove65), (EN.Certificate.SharedKeys.v05445, maskMove74), (EN.Certificate.SharedKeys.v09519, maskMove53), (EN.Certificate.SharedKeys.v07590, maskMove68), (EN.Certificate.SharedKeys.v10371, maskMove54), (EN.Certificate.SharedKeys.v09569, maskMove75), (EN.Certificate.SharedKeys.v12765, maskMove55), (EN.Certificate.SharedKeys.v12807, maskMove69), (EN.Certificate.SharedKeys.v13532, maskMove56), (EN.Certificate.SharedKeys.v07609, maskMove76), (EN.Certificate.SharedKeys.v12783, maskMove61), (EN.Certificate.SharedKeys.v10349, maskMove72), (EN.Certificate.SharedKeys.v13561, maskMove62), (EN.Certificate.SharedKeys.v10349, maskMove77), (EN.Certificate.SharedKeys.v13561, maskMove63), (EN.Certificate.SharedKeys.v13574, maskMove73), (EN.Certificate.SharedKeys.v14642, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00220.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2530395) 33554432, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05420, maskMove0), (EN.Certificate.SharedKeys.v16334, maskMove78), (EN.Certificate.SharedKeys.v17112, maskMove79), (EN.Certificate.SharedKeys.v17112, maskMove80), (EN.Certificate.SharedKeys.v18716, maskMove81), (EN.Certificate.SharedKeys.v18217, maskMove82), (EN.Certificate.SharedKeys.v19100, maskMove83), (EN.Certificate.SharedKeys.v22328, maskMove84), (EN.Certificate.SharedKeys.v22966, maskMove85), (EN.Certificate.SharedKeys.v18217, maskMove2), (EN.Certificate.SharedKeys.v22328, maskMove4), (EN.Certificate.SharedKeys.v19100, maskMove6), (EN.Certificate.SharedKeys.v22966, maskMove8), (EN.Certificate.SharedKeys.v25669, maskMove10), (EN.Certificate.SharedKeys.v26172, maskMove12), (EN.Certificate.SharedKeys.v26172, maskMove14), (EN.Certificate.SharedKeys.v27022, maskMove16), (EN.Certificate.SharedKeys.v24550, maskMove34), (EN.Certificate.SharedKeys.v24897, maskMove36), (EN.Certificate.SharedKeys.v24897, maskMove38), (EN.Certificate.SharedKeys.v27310, maskMove40), (EN.Certificate.SharedKeys.v27521, maskMove42), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v28489, maskMove46), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v27521, maskMove18), (EN.Certificate.SharedKeys.v28489, maskMove20), (EN.Certificate.SharedKeys.v27825, maskMove22), (EN.Certificate.SharedKeys.v29149, maskMove24), (EN.Certificate.SharedKeys.v29683, maskMove26), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29800, maskMove30), (EN.Certificate.SharedKeys.v29892, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2204827) 33554432, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05419, maskMove86), (EN.Certificate.SharedKeys.v16897, maskMove87), (EN.Certificate.SharedKeys.v17112, maskMove79), (EN.Certificate.SharedKeys.v18613, maskMove88), (EN.Certificate.SharedKeys.v18716, maskMove81), (EN.Certificate.SharedKeys.v18963, maskMove89), (EN.Certificate.SharedKeys.v19100, maskMove83), (EN.Certificate.SharedKeys.v22886, maskMove90), (EN.Certificate.SharedKeys.v22966, maskMove85), (EN.Certificate.SharedKeys.v22146, maskMove3), (EN.Certificate.SharedKeys.v22328, maskMove4), (EN.Certificate.SharedKeys.v22886, maskMove7), (EN.Certificate.SharedKeys.v22966, maskMove8), (EN.Certificate.SharedKeys.v26062, maskMove11), (EN.Certificate.SharedKeys.v26172, maskMove12), (EN.Certificate.SharedKeys.v26984, maskMove15), (EN.Certificate.SharedKeys.v27022, maskMove16), (EN.Certificate.SharedKeys.v24858, maskMove35), (EN.Certificate.SharedKeys.v24897, maskMove36), (EN.Certificate.SharedKeys.v27291, maskMove91), (EN.Certificate.SharedKeys.v27310, maskMove40), (EN.Certificate.SharedKeys.v27759, maskMove43), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v29083, maskMove47), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v28434, maskMove19), (EN.Certificate.SharedKeys.v28489, maskMove20), (EN.Certificate.SharedKeys.v29083, maskMove23), (EN.Certificate.SharedKeys.v29149, maskMove24), (EN.Certificate.SharedKeys.v29734, maskMove27), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29846, maskMove31), (EN.Certificate.SharedKeys.v29892, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2204827) 33554432, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05419, maskMove86), (EN.Certificate.SharedKeys.v16897, maskMove87), (EN.Certificate.SharedKeys.v17112, maskMove79), (EN.Certificate.SharedKeys.v18613, maskMove88), (EN.Certificate.SharedKeys.v18716, maskMove81), (EN.Certificate.SharedKeys.v18963, maskMove89), (EN.Certificate.SharedKeys.v19100, maskMove83), (EN.Certificate.SharedKeys.v22886, maskMove90), (EN.Certificate.SharedKeys.v22966, maskMove85), (EN.Certificate.SharedKeys.v22146, maskMove3), (EN.Certificate.SharedKeys.v22328, maskMove4), (EN.Certificate.SharedKeys.v22886, maskMove7), (EN.Certificate.SharedKeys.v22966, maskMove8), (EN.Certificate.SharedKeys.v26062, maskMove11), (EN.Certificate.SharedKeys.v26172, maskMove12), (EN.Certificate.SharedKeys.v26984, maskMove15), (EN.Certificate.SharedKeys.v27022, maskMove16), (EN.Certificate.SharedKeys.v24858, maskMove35), (EN.Certificate.SharedKeys.v24897, maskMove36), (EN.Certificate.SharedKeys.v27291, maskMove91), (EN.Certificate.SharedKeys.v27310, maskMove40), (EN.Certificate.SharedKeys.v27759, maskMove43), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v29083, maskMove47), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v28434, maskMove19), (EN.Certificate.SharedKeys.v28489, maskMove20), (EN.Certificate.SharedKeys.v29083, maskMove23), (EN.Certificate.SharedKeys.v29149, maskMove24), (EN.Certificate.SharedKeys.v29734, maskMove27), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29846, maskMove31), (EN.Certificate.SharedKeys.v29892, maskMove32)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-8947189) 67108864, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05418, maskMove86), (EN.Certificate.SharedKeys.v17976, maskMove92), (EN.Certificate.SharedKeys.v18217, maskMove82), (EN.Certificate.SharedKeys.v18963, maskMove89), (EN.Certificate.SharedKeys.v19100, maskMove83), (EN.Certificate.SharedKeys.v22146, maskMove93), (EN.Certificate.SharedKeys.v22328, maskMove84), (EN.Certificate.SharedKeys.v22886, maskMove90), (EN.Certificate.SharedKeys.v22966, maskMove85), (EN.Certificate.SharedKeys.v24630, maskMove9), (EN.Certificate.SharedKeys.v25669, maskMove10), (EN.Certificate.SharedKeys.v26062, maskMove11), (EN.Certificate.SharedKeys.v26172, maskMove12), (EN.Certificate.SharedKeys.v26062, maskMove13), (EN.Certificate.SharedKeys.v26172, maskMove14), (EN.Certificate.SharedKeys.v26984, maskMove15), (EN.Certificate.SharedKeys.v27022, maskMove16), (EN.Certificate.SharedKeys.v27446, maskMove94), (EN.Certificate.SharedKeys.v27521, maskMove42), (EN.Certificate.SharedKeys.v27759, maskMove43), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v28434, maskMove45), (EN.Certificate.SharedKeys.v28489, maskMove46), (EN.Certificate.SharedKeys.v29083, maskMove47), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v29661, maskMove25), (EN.Certificate.SharedKeys.v29683, maskMove26), (EN.Certificate.SharedKeys.v29734, maskMove27), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29734, maskMove29), (EN.Certificate.SharedKeys.v29800, maskMove30), (EN.Certificate.SharedKeys.v29846, maskMove31), (EN.Certificate.SharedKeys.v29892, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8947189) 67108864, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05418, maskMove86), (EN.Certificate.SharedKeys.v17976, maskMove92), (EN.Certificate.SharedKeys.v18217, maskMove82), (EN.Certificate.SharedKeys.v18963, maskMove89), (EN.Certificate.SharedKeys.v19100, maskMove83), (EN.Certificate.SharedKeys.v22146, maskMove93), (EN.Certificate.SharedKeys.v22328, maskMove84), (EN.Certificate.SharedKeys.v22886, maskMove90), (EN.Certificate.SharedKeys.v22966, maskMove85), (EN.Certificate.SharedKeys.v24630, maskMove9), (EN.Certificate.SharedKeys.v25669, maskMove10), (EN.Certificate.SharedKeys.v26062, maskMove11), (EN.Certificate.SharedKeys.v26172, maskMove12), (EN.Certificate.SharedKeys.v26062, maskMove13), (EN.Certificate.SharedKeys.v26172, maskMove14), (EN.Certificate.SharedKeys.v26984, maskMove15), (EN.Certificate.SharedKeys.v27022, maskMove16), (EN.Certificate.SharedKeys.v27446, maskMove94), (EN.Certificate.SharedKeys.v27521, maskMove42), (EN.Certificate.SharedKeys.v27759, maskMove43), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v28434, maskMove45), (EN.Certificate.SharedKeys.v28489, maskMove46), (EN.Certificate.SharedKeys.v29083, maskMove47), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v29661, maskMove25), (EN.Certificate.SharedKeys.v29683, maskMove26), (EN.Certificate.SharedKeys.v29734, maskMove27), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29734, maskMove29), (EN.Certificate.SharedKeys.v29800, maskMove30), (EN.Certificate.SharedKeys.v29846, maskMove31), (EN.Certificate.SharedKeys.v29892, maskMove32)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (552801) 67108864, #[(⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05417, maskMove0), (EN.Certificate.SharedKeys.v24468, maskMove33), (EN.Certificate.SharedKeys.v24550, maskMove34), (EN.Certificate.SharedKeys.v24858, maskMove35), (EN.Certificate.SharedKeys.v24897, maskMove36), (EN.Certificate.SharedKeys.v24858, maskMove95), (EN.Certificate.SharedKeys.v24897, maskMove38), (EN.Certificate.SharedKeys.v27291, maskMove91), (EN.Certificate.SharedKeys.v27310, maskMove40), (EN.Certificate.SharedKeys.v27446, maskMove94), (EN.Certificate.SharedKeys.v27521, maskMove42), (EN.Certificate.SharedKeys.v27759, maskMove43), (EN.Certificate.SharedKeys.v27825, maskMove44), (EN.Certificate.SharedKeys.v28434, maskMove45), (EN.Certificate.SharedKeys.v28489, maskMove46), (EN.Certificate.SharedKeys.v29083, maskMove47), (EN.Certificate.SharedKeys.v29149, maskMove48), (EN.Certificate.SharedKeys.v27446, maskMove17), (EN.Certificate.SharedKeys.v27521, maskMove18), (EN.Certificate.SharedKeys.v28434, maskMove19), (EN.Certificate.SharedKeys.v28489, maskMove20), (EN.Certificate.SharedKeys.v27759, maskMove21), (EN.Certificate.SharedKeys.v27825, maskMove22), (EN.Certificate.SharedKeys.v29083, maskMove23), (EN.Certificate.SharedKeys.v29149, maskMove24), (EN.Certificate.SharedKeys.v29661, maskMove25), (EN.Certificate.SharedKeys.v29683, maskMove26), (EN.Certificate.SharedKeys.v29734, maskMove27), (EN.Certificate.SharedKeys.v29800, maskMove28), (EN.Certificate.SharedKeys.v29734, maskMove29), (EN.Certificate.SharedKeys.v29800, maskMove30), (EN.Certificate.SharedKeys.v29846, maskMove31), (EN.Certificate.SharedKeys.v29892, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7838123) 67108864, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05427, maskMove0), (EN.Certificate.SharedKeys.v16335, maskMove78), (EN.Certificate.SharedKeys.v17113, maskMove79), (EN.Certificate.SharedKeys.v17119, maskMove80), (EN.Certificate.SharedKeys.v18717, maskMove81), (EN.Certificate.SharedKeys.v18219, maskMove82), (EN.Certificate.SharedKeys.v19101, maskMove83), (EN.Certificate.SharedKeys.v22329, maskMove84), (EN.Certificate.SharedKeys.v22967, maskMove85), (EN.Certificate.SharedKeys.v18226, maskMove2), (EN.Certificate.SharedKeys.v22336, maskMove4), (EN.Certificate.SharedKeys.v19116, maskMove6), (EN.Certificate.SharedKeys.v22975, maskMove8), (EN.Certificate.SharedKeys.v25671, maskMove10), (EN.Certificate.SharedKeys.v26173, maskMove12), (EN.Certificate.SharedKeys.v26181, maskMove14), (EN.Certificate.SharedKeys.v27023, maskMove16), (EN.Certificate.SharedKeys.v24545, maskMove34), (EN.Certificate.SharedKeys.v24896, maskMove36), (EN.Certificate.SharedKeys.v24904, maskMove38), (EN.Certificate.SharedKeys.v27311, maskMove40), (EN.Certificate.SharedKeys.v27520, maskMove42), (EN.Certificate.SharedKeys.v27824, maskMove44), (EN.Certificate.SharedKeys.v28490, maskMove46), (EN.Certificate.SharedKeys.v29150, maskMove48), (EN.Certificate.SharedKeys.v27528, maskMove18), (EN.Certificate.SharedKeys.v28498, maskMove20), (EN.Certificate.SharedKeys.v27833, maskMove22), (EN.Certificate.SharedKeys.v29159, maskMove24), (EN.Certificate.SharedKeys.v29684, maskMove26), (EN.Certificate.SharedKeys.v29801, maskMove28), (EN.Certificate.SharedKeys.v29806, maskMove30), (EN.Certificate.SharedKeys.v29893, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (858861) 16777216, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05426, maskMove0), (EN.Certificate.SharedKeys.v16898, maskMove87), (EN.Certificate.SharedKeys.v17113, maskMove79), (EN.Certificate.SharedKeys.v18614, maskMove88), (EN.Certificate.SharedKeys.v18717, maskMove81), (EN.Certificate.SharedKeys.v18964, maskMove89), (EN.Certificate.SharedKeys.v19101, maskMove83), (EN.Certificate.SharedKeys.v22887, maskMove90), (EN.Certificate.SharedKeys.v22967, maskMove85), (EN.Certificate.SharedKeys.v22154, maskMove3), (EN.Certificate.SharedKeys.v22336, maskMove4), (EN.Certificate.SharedKeys.v22893, maskMove7), (EN.Certificate.SharedKeys.v22975, maskMove8), (EN.Certificate.SharedKeys.v26063, maskMove11), (EN.Certificate.SharedKeys.v26173, maskMove12), (EN.Certificate.SharedKeys.v26985, maskMove15), (EN.Certificate.SharedKeys.v27023, maskMove16), (EN.Certificate.SharedKeys.v24857, maskMove96), (EN.Certificate.SharedKeys.v24896, maskMove36), (EN.Certificate.SharedKeys.v27291, maskMove97), (EN.Certificate.SharedKeys.v27311, maskMove40), (EN.Certificate.SharedKeys.v27758, maskMove43), (EN.Certificate.SharedKeys.v27824, maskMove44), (EN.Certificate.SharedKeys.v29084, maskMove47), (EN.Certificate.SharedKeys.v29150, maskMove48), (EN.Certificate.SharedKeys.v28443, maskMove19), (EN.Certificate.SharedKeys.v28498, maskMove20), (EN.Certificate.SharedKeys.v29093, maskMove23), (EN.Certificate.SharedKeys.v29159, maskMove24), (EN.Certificate.SharedKeys.v29735, maskMove27), (EN.Certificate.SharedKeys.v29801, maskMove28), (EN.Certificate.SharedKeys.v29847, maskMove31), (EN.Certificate.SharedKeys.v29893, maskMove32)]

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
  replayPatternAt 4 ⟨700, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1102577) 33554432, #[(⟨6, 700, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05425, maskMove0), (EN.Certificate.SharedKeys.v16904, maskMove98), (EN.Certificate.SharedKeys.v17119, maskMove80), (EN.Certificate.SharedKeys.v18614, maskMove88), (EN.Certificate.SharedKeys.v18717, maskMove81), (EN.Certificate.SharedKeys.v22147, maskMove93), (EN.Certificate.SharedKeys.v22329, maskMove84), (EN.Certificate.SharedKeys.v22887, maskMove90), (EN.Certificate.SharedKeys.v22967, maskMove85), (EN.Certificate.SharedKeys.v18969, maskMove5), (EN.Certificate.SharedKeys.v19116, maskMove6), (EN.Certificate.SharedKeys.v22893, maskMove7), (EN.Certificate.SharedKeys.v22975, maskMove8), (EN.Certificate.SharedKeys.v26071, maskMove13), (EN.Certificate.SharedKeys.v26181, maskMove14), (EN.Certificate.SharedKeys.v26985, maskMove15), (EN.Certificate.SharedKeys.v27023, maskMove16), (EN.Certificate.SharedKeys.v24858, maskMove37), (EN.Certificate.SharedKeys.v24904, maskMove38), (EN.Certificate.SharedKeys.v27291, maskMove97), (EN.Certificate.SharedKeys.v27311, maskMove40), (EN.Certificate.SharedKeys.v28435, maskMove45), (EN.Certificate.SharedKeys.v28490, maskMove46), (EN.Certificate.SharedKeys.v29084, maskMove47), (EN.Certificate.SharedKeys.v29150, maskMove48), (EN.Certificate.SharedKeys.v27767, maskMove21), (EN.Certificate.SharedKeys.v27833, maskMove22), (EN.Certificate.SharedKeys.v29093, maskMove23), (EN.Certificate.SharedKeys.v29159, maskMove24), (EN.Certificate.SharedKeys.v29740, maskMove29), (EN.Certificate.SharedKeys.v29806, maskMove30), (EN.Certificate.SharedKeys.v29847, maskMove31), (EN.Certificate.SharedKeys.v29893, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00700.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05680
end
