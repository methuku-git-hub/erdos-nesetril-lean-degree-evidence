module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[2, 3, 0, 5, 4, 1, 6], #[2, 5, 0, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 2, 5, 0, 1, 4, 6], #[3, 4, 1, 0, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-92205) 33554432, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04966, maskMove0), (EN.Certificate.SharedKeys.v16256, maskMove1), (EN.Certificate.SharedKeys.v16902, maskMove2), (EN.Certificate.SharedKeys.v18011, maskMove3), (EN.Certificate.SharedKeys.v18445, maskMove4), (EN.Certificate.SharedKeys.v17026, maskMove5), (EN.Certificate.SharedKeys.v18456, maskMove6), (EN.Certificate.SharedKeys.v21918, maskMove7), (EN.Certificate.SharedKeys.v22537, maskMove8), (EN.Certificate.SharedKeys.v22031, maskMove9), (EN.Certificate.SharedKeys.v22156, maskMove10), (EN.Certificate.SharedKeys.v22657, maskMove11), (EN.Certificate.SharedKeys.v22722, maskMove12), (EN.Certificate.SharedKeys.v24698, maskMove13), (EN.Certificate.SharedKeys.v25754, maskMove14), (EN.Certificate.SharedKeys.v26505, maskMove15), (EN.Certificate.SharedKeys.v26560, maskMove16), (EN.Certificate.SharedKeys.v18211, maskMove17), (EN.Certificate.SharedKeys.v22167, maskMove18), (EN.Certificate.SharedKeys.v25636, maskMove19), (EN.Certificate.SharedKeys.v25772, maskMove20), (EN.Certificate.SharedKeys.v19044, maskMove21), (EN.Certificate.SharedKeys.v22740, maskMove22), (EN.Certificate.SharedKeys.v26022, maskMove23), (EN.Certificate.SharedKeys.v26593, maskMove24), (EN.Certificate.SharedKeys.v27416, maskMove25), (EN.Certificate.SharedKeys.v27439, maskMove26), (EN.Certificate.SharedKeys.v27544, maskMove27), (EN.Certificate.SharedKeys.v27599, maskMove28), (EN.Certificate.SharedKeys.v27506, maskMove29), (EN.Certificate.SharedKeys.v27606, maskMove30), (EN.Certificate.SharedKeys.v27686, maskMove31), (EN.Certificate.SharedKeys.v27721, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1410705) 67108864, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04965, maskMove0), (EN.Certificate.SharedKeys.v16681, maskMove33), (EN.Certificate.SharedKeys.v17018, maskMove34), (EN.Certificate.SharedKeys.v18011, maskMove3), (EN.Certificate.SharedKeys.v18445, maskMove4), (EN.Certificate.SharedKeys.v21789, maskMove35), (EN.Certificate.SharedKeys.v21908, maskMove36), (EN.Certificate.SharedKeys.v21918, maskMove7), (EN.Certificate.SharedKeys.v22537, maskMove8), (EN.Certificate.SharedKeys.v18923, maskMove37), (EN.Certificate.SharedKeys.v19029, maskMove38), (EN.Certificate.SharedKeys.v22657, maskMove11), (EN.Certificate.SharedKeys.v22722, maskMove12), (EN.Certificate.SharedKeys.v25962, maskMove39), (EN.Certificate.SharedKeys.v25997, maskMove40), (EN.Certificate.SharedKeys.v26505, maskMove15), (EN.Certificate.SharedKeys.v26560, maskMove16), (EN.Certificate.SharedKeys.v24471, maskMove41), (EN.Certificate.SharedKeys.v24693, maskMove42), (EN.Certificate.SharedKeys.v25636, maskMove19), (EN.Certificate.SharedKeys.v25772, maskMove20), (EN.Certificate.SharedKeys.v25974, maskMove43), (EN.Certificate.SharedKeys.v26538, maskMove44), (EN.Certificate.SharedKeys.v26022, maskMove23), (EN.Certificate.SharedKeys.v26593, maskMove24), (EN.Certificate.SharedKeys.v27458, maskMove45), (EN.Certificate.SharedKeys.v27499, maskMove46), (EN.Certificate.SharedKeys.v27544, maskMove27), (EN.Certificate.SharedKeys.v27599, maskMove28), (EN.Certificate.SharedKeys.v27630, maskMove47), (EN.Certificate.SharedKeys.v27679, maskMove48), (EN.Certificate.SharedKeys.v27686, maskMove31), (EN.Certificate.SharedKeys.v27721, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (438265) 67108864, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04964, maskMove0), (EN.Certificate.SharedKeys.v16674, maskMove49), (EN.Certificate.SharedKeys.v17996, maskMove50), (EN.Certificate.SharedKeys.v17026, maskMove5), (EN.Certificate.SharedKeys.v18456, maskMove6), (EN.Certificate.SharedKeys.v21789, maskMove35), (EN.Certificate.SharedKeys.v21908, maskMove36), (EN.Certificate.SharedKeys.v21918, maskMove7), (EN.Certificate.SharedKeys.v22537, maskMove8), (EN.Certificate.SharedKeys.v24463, maskMove51), (EN.Certificate.SharedKeys.v25626, maskMove52), (EN.Certificate.SharedKeys.v24698, maskMove13), (EN.Certificate.SharedKeys.v25754, maskMove14), (EN.Certificate.SharedKeys.v25962, maskMove39), (EN.Certificate.SharedKeys.v25997, maskMove40), (EN.Certificate.SharedKeys.v26505, maskMove15), (EN.Certificate.SharedKeys.v26560, maskMove16), (EN.Certificate.SharedKeys.v18931, maskMove53), (EN.Certificate.SharedKeys.v22667, maskMove54), (EN.Certificate.SharedKeys.v19044, maskMove21), (EN.Certificate.SharedKeys.v22740, maskMove22), (EN.Certificate.SharedKeys.v25974, maskMove43), (EN.Certificate.SharedKeys.v26538, maskMove44), (EN.Certificate.SharedKeys.v26022, maskMove23), (EN.Certificate.SharedKeys.v26593, maskMove24), (EN.Certificate.SharedKeys.v27450, maskMove55), (EN.Certificate.SharedKeys.v27551, maskMove56), (EN.Certificate.SharedKeys.v27506, maskMove29), (EN.Certificate.SharedKeys.v27606, maskMove30), (EN.Certificate.SharedKeys.v27630, maskMove47), (EN.Certificate.SharedKeys.v27679, maskMove48), (EN.Certificate.SharedKeys.v27686, maskMove31), (EN.Certificate.SharedKeys.v27721, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (323319) 8388608, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04963, maskMove0), (EN.Certificate.SharedKeys.v17968, maskMove57), (EN.Certificate.SharedKeys.v18206, maskMove58), (EN.Certificate.SharedKeys.v22031, maskMove9), (EN.Certificate.SharedKeys.v22156, maskMove10), (EN.Certificate.SharedKeys.v18923, maskMove37), (EN.Certificate.SharedKeys.v19029, maskMove38), (EN.Certificate.SharedKeys.v22657, maskMove11), (EN.Certificate.SharedKeys.v22722, maskMove12), (EN.Certificate.SharedKeys.v24463, maskMove51), (EN.Certificate.SharedKeys.v25626, maskMove52), (EN.Certificate.SharedKeys.v24698, maskMove13), (EN.Certificate.SharedKeys.v25754, maskMove14), (EN.Certificate.SharedKeys.v25962, maskMove39), (EN.Certificate.SharedKeys.v25997, maskMove40), (EN.Certificate.SharedKeys.v26505, maskMove15), (EN.Certificate.SharedKeys.v26560, maskMove16), (EN.Certificate.SharedKeys.v27395, maskMove59), (EN.Certificate.SharedKeys.v27408, maskMove60), (EN.Certificate.SharedKeys.v27416, maskMove25), (EN.Certificate.SharedKeys.v27439, maskMove26), (EN.Certificate.SharedKeys.v27458, maskMove45), (EN.Certificate.SharedKeys.v27499, maskMove46), (EN.Certificate.SharedKeys.v27544, maskMove27), (EN.Certificate.SharedKeys.v27599, maskMove28), (EN.Certificate.SharedKeys.v27450, maskMove55), (EN.Certificate.SharedKeys.v27551, maskMove56), (EN.Certificate.SharedKeys.v27506, maskMove29), (EN.Certificate.SharedKeys.v27606, maskMove30), (EN.Certificate.SharedKeys.v27630, maskMove47), (EN.Certificate.SharedKeys.v27679, maskMove48), (EN.Certificate.SharedKeys.v27686, maskMove31), (EN.Certificate.SharedKeys.v27721, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-556397) 33554432, #[(⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04962, maskMove0), (EN.Certificate.SharedKeys.v17974, maskMove61), (EN.Certificate.SharedKeys.v22040, maskMove62), (EN.Certificate.SharedKeys.v18211, maskMove17), (EN.Certificate.SharedKeys.v22167, maskMove18), (EN.Certificate.SharedKeys.v24471, maskMove41), (EN.Certificate.SharedKeys.v24693, maskMove42), (EN.Certificate.SharedKeys.v25636, maskMove19), (EN.Certificate.SharedKeys.v25772, maskMove20), (EN.Certificate.SharedKeys.v18931, maskMove53), (EN.Certificate.SharedKeys.v22667, maskMove54), (EN.Certificate.SharedKeys.v19044, maskMove21), (EN.Certificate.SharedKeys.v22740, maskMove22), (EN.Certificate.SharedKeys.v25974, maskMove43), (EN.Certificate.SharedKeys.v26538, maskMove44), (EN.Certificate.SharedKeys.v26022, maskMove23), (EN.Certificate.SharedKeys.v26593, maskMove24), (EN.Certificate.SharedKeys.v27395, maskMove59), (EN.Certificate.SharedKeys.v27408, maskMove60), (EN.Certificate.SharedKeys.v27416, maskMove25), (EN.Certificate.SharedKeys.v27439, maskMove26), (EN.Certificate.SharedKeys.v27458, maskMove45), (EN.Certificate.SharedKeys.v27499, maskMove46), (EN.Certificate.SharedKeys.v27544, maskMove27), (EN.Certificate.SharedKeys.v27599, maskMove28), (EN.Certificate.SharedKeys.v27450, maskMove55), (EN.Certificate.SharedKeys.v27551, maskMove56), (EN.Certificate.SharedKeys.v27506, maskMove29), (EN.Certificate.SharedKeys.v27606, maskMove30), (EN.Certificate.SharedKeys.v27630, maskMove47), (EN.Certificate.SharedKeys.v27679, maskMove48), (EN.Certificate.SharedKeys.v27686, maskMove31), (EN.Certificate.SharedKeys.v27721, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, maskMove63), (EN.Certificate.SharedKeys.v00027, maskMove64), (EN.Certificate.SharedKeys.v00074, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, maskMove63), (EN.Certificate.SharedKeys.v00017, maskMove66), (EN.Certificate.SharedKeys.v00074, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-144333) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, maskMove66), (EN.Certificate.SharedKeys.v00114, maskMove67), (EN.Certificate.SharedKeys.v00270, maskMove68), (EN.Certificate.SharedKeys.v00402, maskMove69), (EN.Certificate.SharedKeys.v00576, maskMove70)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-14699699) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00014, maskMove66), (EN.Certificate.SharedKeys.v00225, maskMove71), (EN.Certificate.SharedKeys.v00402, maskMove69), (EN.Certificate.SharedKeys.v00471, maskMove72), (EN.Certificate.SharedKeys.v00576, maskMove70)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1608243) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, maskMove66), (EN.Certificate.SharedKeys.v00162, maskMove73), (EN.Certificate.SharedKeys.v00270, maskMove68), (EN.Certificate.SharedKeys.v00471, maskMove72), (EN.Certificate.SharedKeys.v00576, maskMove70)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (854729) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00238, maskMove74), (EN.Certificate.SharedKeys.v00808, maskMove75), (EN.Certificate.SharedKeys.v01241, maskMove76), (EN.Certificate.SharedKeys.v01379, maskMove77), (EN.Certificate.SharedKeys.v02152, maskMove78), (EN.Certificate.SharedKeys.v01955, maskMove79), (EN.Certificate.SharedKeys.v02240, maskMove80), (EN.Certificate.SharedKeys.v02723, maskMove81), (EN.Certificate.SharedKeys.v03058, maskMove82)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4953831) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00222, maskMove74), (EN.Certificate.SharedKeys.v01083, maskMove83), (EN.Certificate.SharedKeys.v01379, maskMove77), (EN.Certificate.SharedKeys.v01904, maskMove84), (EN.Certificate.SharedKeys.v02152, maskMove78), (EN.Certificate.SharedKeys.v02521, maskMove85), (EN.Certificate.SharedKeys.v02723, maskMove81), (EN.Certificate.SharedKeys.v02773, maskMove86), (EN.Certificate.SharedKeys.v03058, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-6913747) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00228, maskMove74), (EN.Certificate.SharedKeys.v00861, maskMove87), (EN.Certificate.SharedKeys.v01241, maskMove76), (EN.Certificate.SharedKeys.v01904, maskMove84), (EN.Certificate.SharedKeys.v02152, maskMove78), (EN.Certificate.SharedKeys.v01410, maskMove88), (EN.Certificate.SharedKeys.v02240, maskMove80), (EN.Certificate.SharedKeys.v02773, maskMove86), (EN.Certificate.SharedKeys.v03058, maskMove82)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (337403) 4194304, #[(⟨4, 13, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00220, maskMove74), (EN.Certificate.SharedKeys.v01000, maskMove89), (EN.Certificate.SharedKeys.v01955, maskMove79), (EN.Certificate.SharedKeys.v01410, maskMove88), (EN.Certificate.SharedKeys.v02240, maskMove80), (EN.Certificate.SharedKeys.v02521, maskMove85), (EN.Certificate.SharedKeys.v02723, maskMove81), (EN.Certificate.SharedKeys.v02773, maskMove86), (EN.Certificate.SharedKeys.v03058, maskMove82)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1950609) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01090, maskMove90), (EN.Certificate.SharedKeys.v03925, maskMove91), (EN.Certificate.SharedKeys.v04247, maskMove92), (EN.Certificate.SharedKeys.v05145, maskMove93), (EN.Certificate.SharedKeys.v05866, maskMove94), (EN.Certificate.SharedKeys.v05452, maskMove95), (EN.Certificate.SharedKeys.v06301, maskMove96), (EN.Certificate.SharedKeys.v08276, maskMove97), (EN.Certificate.SharedKeys.v08763, maskMove98), (EN.Certificate.SharedKeys.v06025, maskMove99), (EN.Certificate.SharedKeys.v06362, maskMove100), (EN.Certificate.SharedKeys.v08644, maskMove101), (EN.Certificate.SharedKeys.v08902, maskMove102), (EN.Certificate.SharedKeys.v09577, maskMove103), (EN.Certificate.SharedKeys.v09734, maskMove104), (EN.Certificate.SharedKeys.v10011, maskMove105), (EN.Certificate.SharedKeys.v10206, maskMove106)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-9269869) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01078, maskMove90), (EN.Certificate.SharedKeys.v04973, maskMove107), (EN.Certificate.SharedKeys.v05452, maskMove95), (EN.Certificate.SharedKeys.v06002, maskMove108), (EN.Certificate.SharedKeys.v06301, maskMove96), (EN.Certificate.SharedKeys.v07095, maskMove109), (EN.Certificate.SharedKeys.v08276, maskMove97), (EN.Certificate.SharedKeys.v08572, maskMove110), (EN.Certificate.SharedKeys.v08763, maskMove98), (EN.Certificate.SharedKeys.v09495, maskMove111), (EN.Certificate.SharedKeys.v09577, maskMove103), (EN.Certificate.SharedKeys.v09601, maskMove112), (EN.Certificate.SharedKeys.v09734, maskMove104), (EN.Certificate.SharedKeys.v09794, maskMove113), (EN.Certificate.SharedKeys.v10011, maskMove105), (EN.Certificate.SharedKeys.v10045, maskMove114), (EN.Certificate.SharedKeys.v10206, maskMove106)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 1, 6, 0, 2, 4, 5], #[3, 1, 4, 0, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[5, 4, 3, 2, 1, 0, 6], #[5, 4, 3, 2, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[4, 5, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-955995) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01085, maskMove0), (EN.Certificate.SharedKeys.v03962, maskMove1), (EN.Certificate.SharedKeys.v04247, maskMove2), (EN.Certificate.SharedKeys.v05193, maskMove3), (EN.Certificate.SharedKeys.v05866, maskMove4), (EN.Certificate.SharedKeys.v06002, maskMove5), (EN.Certificate.SharedKeys.v06301, maskMove6), (EN.Certificate.SharedKeys.v08572, maskMove7), (EN.Certificate.SharedKeys.v08763, maskMove8), (EN.Certificate.SharedKeys.v05467, maskMove9), (EN.Certificate.SharedKeys.v06362, maskMove10), (EN.Certificate.SharedKeys.v08333, maskMove11), (EN.Certificate.SharedKeys.v08902, maskMove12), (EN.Certificate.SharedKeys.v09601, maskMove13), (EN.Certificate.SharedKeys.v09734, maskMove14), (EN.Certificate.SharedKeys.v10045, maskMove15), (EN.Certificate.SharedKeys.v10206, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4197727) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01081, maskMove0), (EN.Certificate.SharedKeys.v04742, maskMove17), (EN.Certificate.SharedKeys.v05145, maskMove18), (EN.Certificate.SharedKeys.v05193, maskMove3), (EN.Certificate.SharedKeys.v05866, maskMove4), (EN.Certificate.SharedKeys.v07095, maskMove19), (EN.Certificate.SharedKeys.v08276, maskMove20), (EN.Certificate.SharedKeys.v08572, maskMove7), (EN.Certificate.SharedKeys.v08763, maskMove8), (EN.Certificate.SharedKeys.v07074, maskMove21), (EN.Certificate.SharedKeys.v08644, maskMove22), (EN.Certificate.SharedKeys.v08333, maskMove11), (EN.Certificate.SharedKeys.v08902, maskMove12), (EN.Certificate.SharedKeys.v09794, maskMove23), (EN.Certificate.SharedKeys.v10011, maskMove24), (EN.Certificate.SharedKeys.v10045, maskMove15), (EN.Certificate.SharedKeys.v10206, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (2078087) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01077, maskMove0), (EN.Certificate.SharedKeys.v04938, maskMove25), (EN.Certificate.SharedKeys.v06025, maskMove26), (EN.Certificate.SharedKeys.v05467, maskMove9), (EN.Certificate.SharedKeys.v06362, maskMove10), (EN.Certificate.SharedKeys.v07074, maskMove21), (EN.Certificate.SharedKeys.v08644, maskMove22), (EN.Certificate.SharedKeys.v08333, maskMove11), (EN.Certificate.SharedKeys.v08902, maskMove12), (EN.Certificate.SharedKeys.v09495, maskMove27), (EN.Certificate.SharedKeys.v09577, maskMove28), (EN.Certificate.SharedKeys.v09601, maskMove13), (EN.Certificate.SharedKeys.v09734, maskMove14), (EN.Certificate.SharedKeys.v09794, maskMove23), (EN.Certificate.SharedKeys.v10011, maskMove24), (EN.Certificate.SharedKeys.v10045, maskMove15), (EN.Certificate.SharedKeys.v10206, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1367181) 33554432, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04974, maskMove29), (EN.Certificate.SharedKeys.v16249, maskMove30), (EN.Certificate.SharedKeys.v16908, maskMove31), (EN.Certificate.SharedKeys.v17021, maskMove32), (EN.Certificate.SharedKeys.v18446, maskMove33), (EN.Certificate.SharedKeys.v18004, maskMove34), (EN.Certificate.SharedKeys.v18461, maskMove35), (EN.Certificate.SharedKeys.v21911, maskMove36), (EN.Certificate.SharedKeys.v22538, maskMove37), (EN.Certificate.SharedKeys.v18207, maskMove38), (EN.Certificate.SharedKeys.v22160, maskMove39), (EN.Certificate.SharedKeys.v19032, maskMove40), (EN.Certificate.SharedKeys.v22726, maskMove41), (EN.Certificate.SharedKeys.v25628, maskMove42), (EN.Certificate.SharedKeys.v25755, maskMove43), (EN.Certificate.SharedKeys.v25999, maskMove44), (EN.Certificate.SharedKeys.v26561, maskMove45), (EN.Certificate.SharedKeys.v22046, maskMove46), (EN.Certificate.SharedKeys.v22178, maskMove47), (EN.Certificate.SharedKeys.v24683, maskMove48), (EN.Certificate.SharedKeys.v25773, maskMove49), (EN.Certificate.SharedKeys.v22676, maskMove50), (EN.Certificate.SharedKeys.v22753, maskMove51), (EN.Certificate.SharedKeys.v26539, maskMove52), (EN.Certificate.SharedKeys.v26594, maskMove53), (EN.Certificate.SharedKeys.v27410, maskMove54), (EN.Certificate.SharedKeys.v27440, maskMove55), (EN.Certificate.SharedKeys.v27500, maskMove56), (EN.Certificate.SharedKeys.v27600, maskMove57), (EN.Certificate.SharedKeys.v27552, maskMove58), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v27680, maskMove60), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2419103) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04973, maskMove29), (EN.Certificate.SharedKeys.v16257, maskMove62), (EN.Certificate.SharedKeys.v16908, maskMove31), (EN.Certificate.SharedKeys.v18013, maskMove63), (EN.Certificate.SharedKeys.v18446, maskMove33), (EN.Certificate.SharedKeys.v17031, maskMove64), (EN.Certificate.SharedKeys.v18461, maskMove35), (EN.Certificate.SharedKeys.v21920, maskMove65), (EN.Certificate.SharedKeys.v22538, maskMove37), (EN.Certificate.SharedKeys.v22034, maskMove66), (EN.Certificate.SharedKeys.v22160, maskMove39), (EN.Certificate.SharedKeys.v22660, maskMove67), (EN.Certificate.SharedKeys.v22726, maskMove41), (EN.Certificate.SharedKeys.v24708, maskMove68), (EN.Certificate.SharedKeys.v25755, maskMove43), (EN.Certificate.SharedKeys.v26506, maskMove69), (EN.Certificate.SharedKeys.v26561, maskMove45), (EN.Certificate.SharedKeys.v18210, maskMove70), (EN.Certificate.SharedKeys.v22178, maskMove47), (EN.Certificate.SharedKeys.v25632, maskMove71), (EN.Certificate.SharedKeys.v25773, maskMove49), (EN.Certificate.SharedKeys.v19052, maskMove72), (EN.Certificate.SharedKeys.v22753, maskMove51), (EN.Certificate.SharedKeys.v26026, maskMove73), (EN.Certificate.SharedKeys.v26594, maskMove53), (EN.Certificate.SharedKeys.v27417, maskMove74), (EN.Certificate.SharedKeys.v27440, maskMove55), (EN.Certificate.SharedKeys.v27545, maskMove75), (EN.Certificate.SharedKeys.v27600, maskMove57), (EN.Certificate.SharedKeys.v27507, maskMove76), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v27687, maskMove77), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (527231) 33554432, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04972, maskMove29), (EN.Certificate.SharedKeys.v16691, maskMove78), (EN.Certificate.SharedKeys.v17021, maskMove32), (EN.Certificate.SharedKeys.v18013, maskMove63), (EN.Certificate.SharedKeys.v18446, maskMove33), (EN.Certificate.SharedKeys.v21792, maskMove79), (EN.Certificate.SharedKeys.v21911, maskMove36), (EN.Certificate.SharedKeys.v21920, maskMove65), (EN.Certificate.SharedKeys.v22538, maskMove37), (EN.Certificate.SharedKeys.v18925, maskMove80), (EN.Certificate.SharedKeys.v19032, maskMove40), (EN.Certificate.SharedKeys.v22660, maskMove67), (EN.Certificate.SharedKeys.v22726, maskMove41), (EN.Certificate.SharedKeys.v25964, maskMove81), (EN.Certificate.SharedKeys.v25999, maskMove44), (EN.Certificate.SharedKeys.v26506, maskMove69), (EN.Certificate.SharedKeys.v26561, maskMove45), (EN.Certificate.SharedKeys.v24473, maskMove82), (EN.Certificate.SharedKeys.v24683, maskMove48), (EN.Certificate.SharedKeys.v25632, maskMove71), (EN.Certificate.SharedKeys.v25773, maskMove49), (EN.Certificate.SharedKeys.v25981, maskMove83), (EN.Certificate.SharedKeys.v26539, maskMove52), (EN.Certificate.SharedKeys.v26026, maskMove73), (EN.Certificate.SharedKeys.v26594, maskMove53), (EN.Certificate.SharedKeys.v27461, maskMove84), (EN.Certificate.SharedKeys.v27500, maskMove56), (EN.Certificate.SharedKeys.v27545, maskMove75), (EN.Certificate.SharedKeys.v27600, maskMove57), (EN.Certificate.SharedKeys.v27631, maskMove85), (EN.Certificate.SharedKeys.v27680, maskMove60), (EN.Certificate.SharedKeys.v27687, maskMove77), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-742165) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04971, maskMove29), (EN.Certificate.SharedKeys.v16693, maskMove86), (EN.Certificate.SharedKeys.v18004, maskMove34), (EN.Certificate.SharedKeys.v17031, maskMove64), (EN.Certificate.SharedKeys.v18461, maskMove35), (EN.Certificate.SharedKeys.v21792, maskMove79), (EN.Certificate.SharedKeys.v21911, maskMove36), (EN.Certificate.SharedKeys.v21920, maskMove65), (EN.Certificate.SharedKeys.v22538, maskMove37), (EN.Certificate.SharedKeys.v24479, maskMove87), (EN.Certificate.SharedKeys.v25628, maskMove42), (EN.Certificate.SharedKeys.v24708, maskMove68), (EN.Certificate.SharedKeys.v25755, maskMove43), (EN.Certificate.SharedKeys.v25964, maskMove81), (EN.Certificate.SharedKeys.v25999, maskMove44), (EN.Certificate.SharedKeys.v26506, maskMove69), (EN.Certificate.SharedKeys.v26561, maskMove45), (EN.Certificate.SharedKeys.v18936, maskMove88), (EN.Certificate.SharedKeys.v22676, maskMove50), (EN.Certificate.SharedKeys.v19052, maskMove72), (EN.Certificate.SharedKeys.v22753, maskMove51), (EN.Certificate.SharedKeys.v25981, maskMove83), (EN.Certificate.SharedKeys.v26539, maskMove52), (EN.Certificate.SharedKeys.v26026, maskMove73), (EN.Certificate.SharedKeys.v26594, maskMove53), (EN.Certificate.SharedKeys.v27464, maskMove89), (EN.Certificate.SharedKeys.v27552, maskMove58), (EN.Certificate.SharedKeys.v27507, maskMove76), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v27631, maskMove85), (EN.Certificate.SharedKeys.v27680, maskMove60), (EN.Certificate.SharedKeys.v27687, maskMove77), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-20133) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04970, maskMove29), (EN.Certificate.SharedKeys.v17969, maskMove90), (EN.Certificate.SharedKeys.v18207, maskMove38), (EN.Certificate.SharedKeys.v22034, maskMove66), (EN.Certificate.SharedKeys.v22160, maskMove39), (EN.Certificate.SharedKeys.v18925, maskMove80), (EN.Certificate.SharedKeys.v19032, maskMove40), (EN.Certificate.SharedKeys.v22660, maskMove67), (EN.Certificate.SharedKeys.v22726, maskMove41), (EN.Certificate.SharedKeys.v24479, maskMove87), (EN.Certificate.SharedKeys.v25628, maskMove42), (EN.Certificate.SharedKeys.v24708, maskMove68), (EN.Certificate.SharedKeys.v25755, maskMove43), (EN.Certificate.SharedKeys.v25964, maskMove81), (EN.Certificate.SharedKeys.v25999, maskMove44), (EN.Certificate.SharedKeys.v26506, maskMove69), (EN.Certificate.SharedKeys.v26561, maskMove45), (EN.Certificate.SharedKeys.v27394, maskMove91), (EN.Certificate.SharedKeys.v27410, maskMove54), (EN.Certificate.SharedKeys.v27417, maskMove74), (EN.Certificate.SharedKeys.v27440, maskMove55), (EN.Certificate.SharedKeys.v27461, maskMove84), (EN.Certificate.SharedKeys.v27500, maskMove56), (EN.Certificate.SharedKeys.v27545, maskMove75), (EN.Certificate.SharedKeys.v27600, maskMove57), (EN.Certificate.SharedKeys.v27464, maskMove89), (EN.Certificate.SharedKeys.v27552, maskMove58), (EN.Certificate.SharedKeys.v27507, maskMove76), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v27631, maskMove85), (EN.Certificate.SharedKeys.v27680, maskMove60), (EN.Certificate.SharedKeys.v27687, maskMove77), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1288643) 67108864, #[(⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04969, maskMove29), (EN.Certificate.SharedKeys.v17963, maskMove92), (EN.Certificate.SharedKeys.v22046, maskMove46), (EN.Certificate.SharedKeys.v18210, maskMove70), (EN.Certificate.SharedKeys.v22178, maskMove47), (EN.Certificate.SharedKeys.v24473, maskMove82), (EN.Certificate.SharedKeys.v24683, maskMove48), (EN.Certificate.SharedKeys.v25632, maskMove71), (EN.Certificate.SharedKeys.v25773, maskMove49), (EN.Certificate.SharedKeys.v18936, maskMove88), (EN.Certificate.SharedKeys.v22676, maskMove50), (EN.Certificate.SharedKeys.v19052, maskMove72), (EN.Certificate.SharedKeys.v22753, maskMove51), (EN.Certificate.SharedKeys.v25981, maskMove83), (EN.Certificate.SharedKeys.v26539, maskMove52), (EN.Certificate.SharedKeys.v26026, maskMove73), (EN.Certificate.SharedKeys.v26594, maskMove53), (EN.Certificate.SharedKeys.v27394, maskMove91), (EN.Certificate.SharedKeys.v27410, maskMove54), (EN.Certificate.SharedKeys.v27417, maskMove74), (EN.Certificate.SharedKeys.v27440, maskMove55), (EN.Certificate.SharedKeys.v27461, maskMove84), (EN.Certificate.SharedKeys.v27500, maskMove56), (EN.Certificate.SharedKeys.v27545, maskMove75), (EN.Certificate.SharedKeys.v27600, maskMove57), (EN.Certificate.SharedKeys.v27464, maskMove89), (EN.Certificate.SharedKeys.v27552, maskMove58), (EN.Certificate.SharedKeys.v27507, maskMove76), (EN.Certificate.SharedKeys.v27607, maskMove59), (EN.Certificate.SharedKeys.v27631, maskMove85), (EN.Certificate.SharedKeys.v27680, maskMove60), (EN.Certificate.SharedKeys.v27687, maskMove77), (EN.Certificate.SharedKeys.v27722, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2286359) 33554432, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04978, maskMove93), (EN.Certificate.SharedKeys.v16252, maskMove30), (EN.Certificate.SharedKeys.v16909, maskMove31), (EN.Certificate.SharedKeys.v17024, maskMove32), (EN.Certificate.SharedKeys.v18449, maskMove33), (EN.Certificate.SharedKeys.v18006, maskMove34), (EN.Certificate.SharedKeys.v18449, maskMove35), (EN.Certificate.SharedKeys.v21913, maskMove36), (EN.Certificate.SharedKeys.v22539, maskMove37), (EN.Certificate.SharedKeys.v18208, maskMove94), (EN.Certificate.SharedKeys.v22164, maskMove39), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v25629, maskMove42), (EN.Certificate.SharedKeys.v25758, maskMove43), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v22037, maskMove46), (EN.Certificate.SharedKeys.v22164, maskMove47), (EN.Certificate.SharedKeys.v24688, maskMove48), (EN.Certificate.SharedKeys.v25758, maskMove49), (EN.Certificate.SharedKeys.v22664, maskMove50), (EN.Certificate.SharedKeys.v22732, maskMove51), (EN.Certificate.SharedKeys.v26512, maskMove52), (EN.Certificate.SharedKeys.v26567, maskMove53), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v27441, maskMove55), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27547, maskMove58), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2286359) 33554432, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04978, maskMove93), (EN.Certificate.SharedKeys.v16252, maskMove30), (EN.Certificate.SharedKeys.v16909, maskMove31), (EN.Certificate.SharedKeys.v17024, maskMove32), (EN.Certificate.SharedKeys.v18449, maskMove33), (EN.Certificate.SharedKeys.v18006, maskMove34), (EN.Certificate.SharedKeys.v18449, maskMove35), (EN.Certificate.SharedKeys.v21913, maskMove36), (EN.Certificate.SharedKeys.v22539, maskMove37), (EN.Certificate.SharedKeys.v18208, maskMove94), (EN.Certificate.SharedKeys.v22164, maskMove39), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v25629, maskMove42), (EN.Certificate.SharedKeys.v25758, maskMove43), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v22037, maskMove46), (EN.Certificate.SharedKeys.v22164, maskMove47), (EN.Certificate.SharedKeys.v24688, maskMove48), (EN.Certificate.SharedKeys.v25758, maskMove49), (EN.Certificate.SharedKeys.v22664, maskMove50), (EN.Certificate.SharedKeys.v22732, maskMove51), (EN.Certificate.SharedKeys.v26512, maskMove52), (EN.Certificate.SharedKeys.v26567, maskMove53), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v27441, maskMove55), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27547, maskMove58), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1106391) 67108864, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04977, maskMove93), (EN.Certificate.SharedKeys.v16692, maskMove78), (EN.Certificate.SharedKeys.v17024, maskMove32), (EN.Certificate.SharedKeys.v18006, maskMove63), (EN.Certificate.SharedKeys.v18449, maskMove33), (EN.Certificate.SharedKeys.v21793, maskMove79), (EN.Certificate.SharedKeys.v21913, maskMove36), (EN.Certificate.SharedKeys.v21913, maskMove65), (EN.Certificate.SharedKeys.v22539, maskMove37), (EN.Certificate.SharedKeys.v18928, maskMove80), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22664, maskMove67), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v25968, maskMove81), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26512, maskMove69), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v24475, maskMove82), (EN.Certificate.SharedKeys.v24688, maskMove48), (EN.Certificate.SharedKeys.v25629, maskMove71), (EN.Certificate.SharedKeys.v25758, maskMove49), (EN.Certificate.SharedKeys.v25968, maskMove83), (EN.Certificate.SharedKeys.v26512, maskMove52), (EN.Certificate.SharedKeys.v26005, maskMove73), (EN.Certificate.SharedKeys.v26567, maskMove53), (EN.Certificate.SharedKeys.v27463, maskMove84), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27547, maskMove75), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27632, maskMove85), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27682, maskMove77), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1106391) 67108864, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04977, maskMove93), (EN.Certificate.SharedKeys.v16692, maskMove78), (EN.Certificate.SharedKeys.v17024, maskMove32), (EN.Certificate.SharedKeys.v18006, maskMove63), (EN.Certificate.SharedKeys.v18449, maskMove33), (EN.Certificate.SharedKeys.v21793, maskMove79), (EN.Certificate.SharedKeys.v21913, maskMove36), (EN.Certificate.SharedKeys.v21913, maskMove65), (EN.Certificate.SharedKeys.v22539, maskMove37), (EN.Certificate.SharedKeys.v18928, maskMove80), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22664, maskMove67), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v25968, maskMove81), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26512, maskMove69), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v24475, maskMove82), (EN.Certificate.SharedKeys.v24688, maskMove48), (EN.Certificate.SharedKeys.v25629, maskMove71), (EN.Certificate.SharedKeys.v25758, maskMove49), (EN.Certificate.SharedKeys.v25968, maskMove83), (EN.Certificate.SharedKeys.v26512, maskMove52), (EN.Certificate.SharedKeys.v26005, maskMove73), (EN.Certificate.SharedKeys.v26567, maskMove53), (EN.Certificate.SharedKeys.v27463, maskMove84), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27547, maskMove75), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27632, maskMove85), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27682, maskMove77), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-343307) 16777216, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04976, maskMove93), (EN.Certificate.SharedKeys.v17966, maskMove95), (EN.Certificate.SharedKeys.v18208, maskMove94), (EN.Certificate.SharedKeys.v22037, maskMove66), (EN.Certificate.SharedKeys.v22164, maskMove39), (EN.Certificate.SharedKeys.v18928, maskMove80), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22664, maskMove67), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v24475, maskMove87), (EN.Certificate.SharedKeys.v25629, maskMove42), (EN.Certificate.SharedKeys.v24688, maskMove68), (EN.Certificate.SharedKeys.v25758, maskMove43), (EN.Certificate.SharedKeys.v25968, maskMove81), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26512, maskMove69), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v27396, maskMove96), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v27414, maskMove97), (EN.Certificate.SharedKeys.v27441, maskMove55), (EN.Certificate.SharedKeys.v27463, maskMove84), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27547, maskMove75), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27463, maskMove98), (EN.Certificate.SharedKeys.v27547, maskMove58), (EN.Certificate.SharedKeys.v27502, maskMove76), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v27632, maskMove85), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27682, maskMove77), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-343307) 16777216, #[(⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04976, maskMove93), (EN.Certificate.SharedKeys.v17966, maskMove95), (EN.Certificate.SharedKeys.v18208, maskMove94), (EN.Certificate.SharedKeys.v22037, maskMove66), (EN.Certificate.SharedKeys.v22164, maskMove39), (EN.Certificate.SharedKeys.v18928, maskMove80), (EN.Certificate.SharedKeys.v19037, maskMove40), (EN.Certificate.SharedKeys.v22664, maskMove67), (EN.Certificate.SharedKeys.v22732, maskMove41), (EN.Certificate.SharedKeys.v24475, maskMove87), (EN.Certificate.SharedKeys.v25629, maskMove42), (EN.Certificate.SharedKeys.v24688, maskMove68), (EN.Certificate.SharedKeys.v25758, maskMove43), (EN.Certificate.SharedKeys.v25968, maskMove81), (EN.Certificate.SharedKeys.v26005, maskMove44), (EN.Certificate.SharedKeys.v26512, maskMove69), (EN.Certificate.SharedKeys.v26567, maskMove45), (EN.Certificate.SharedKeys.v27396, maskMove96), (EN.Certificate.SharedKeys.v27414, maskMove54), (EN.Certificate.SharedKeys.v27414, maskMove97), (EN.Certificate.SharedKeys.v27441, maskMove55), (EN.Certificate.SharedKeys.v27463, maskMove84), (EN.Certificate.SharedKeys.v27502, maskMove56), (EN.Certificate.SharedKeys.v27547, maskMove75), (EN.Certificate.SharedKeys.v27602, maskMove57), (EN.Certificate.SharedKeys.v27463, maskMove98), (EN.Certificate.SharedKeys.v27547, maskMove58), (EN.Certificate.SharedKeys.v27502, maskMove76), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v27632, maskMove85), (EN.Certificate.SharedKeys.v27682, maskMove60), (EN.Certificate.SharedKeys.v27682, maskMove77), (EN.Certificate.SharedKeys.v27723, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-6863863) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00257, maskMove99), (EN.Certificate.SharedKeys.v00845, maskMove100), (EN.Certificate.SharedKeys.v01260, maskMove101), (EN.Certificate.SharedKeys.v01918, maskMove102), (EN.Certificate.SharedKeys.v02182, maskMove103), (EN.Certificate.SharedKeys.v01398, maskMove104), (EN.Certificate.SharedKeys.v02184, maskMove105), (EN.Certificate.SharedKeys.v02757, maskMove106), (EN.Certificate.SharedKeys.v03077, maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3444
  destination := 2924
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19828
  destination := 6892
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134516
  destination := 6892
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150900
  destination := 39658
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 527732
  destination := 39540
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 544116
  destination := 39666
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 658804
  destination := 43878
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 675188
  destination := 44009
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052020
  destination := 39540
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068404
  destination := 43878
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1183092
  destination := 39666
  witness := ⟨#[3, 0, 5, 1, 6, 4, 2], #[1, 3, 6, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1199476
  destination := 44009
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576308
  destination := 44339
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1591668
  destination := 44341
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1592692
  destination := 44343
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706356
  destination := 44342
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707380
  destination := 44343
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723764
  destination := 44351
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3412
  destination := 2420
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134484
  destination := 2936
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1051988
  destination := 6840
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1183060
  destination := 7092
  witness := ⟨#[4, 0, 5, 1, 6, 2, 3], #[1, 3, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1592660
  destination := 44342
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18772
  destination := 2858
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149844
  destination := 39524
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 543060
  destination := 7088
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 674132
  destination := 43888
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067348
  destination := 42100
  witness := ⟨#[2, 3, 0, 5, 4, 1, 6], #[2, 5, 0, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1198420
  destination := 43888
  witness := ⟨#[4, 0, 5, 1, 6, 3, 2], #[1, 3, 6, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1591636
  destination := 44340
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722708
  destination := 44348
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 133460
  destination := 2858
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 657748
  destination := 42100
  witness := ⟨#[3, 2, 5, 0, 1, 4, 6], #[3, 4, 1, 0, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1182036
  destination := 7088
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1706324
  destination := 44340
  witness := ⟨#[5, 1, 6, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[6, 2, 5, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1050964
  destination := 6824
  witness := ⟨#[4, 1, 3, 2, 5, 0, 6], #[5, 1, 3, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[1, 0], #[1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-44796961) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00252, maskMove0), (EN.Certificate.SharedKeys.v01067, maskMove1), (EN.Certificate.SharedKeys.v01923, maskMove2), (EN.Certificate.SharedKeys.v01398, maskMove3), (EN.Certificate.SharedKeys.v02184, maskMove4), (EN.Certificate.SharedKeys.v02546, maskMove5), (EN.Certificate.SharedKeys.v02752, maskMove6), (EN.Certificate.SharedKeys.v02757, maskMove7), (EN.Certificate.SharedKeys.v03077, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-18139481) 67108864, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00259, maskMove9), (EN.Certificate.SharedKeys.v00842, maskMove10), (EN.Certificate.SharedKeys.v01260, maskMove11), (EN.Certificate.SharedKeys.v01389, maskMove12), (EN.Certificate.SharedKeys.v02182, maskMove13), (EN.Certificate.SharedKeys.v01923, maskMove2), (EN.Certificate.SharedKeys.v02184, maskMove4), (EN.Certificate.SharedKeys.v02752, maskMove6), (EN.Certificate.SharedKeys.v03077, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (6749019) 33554432, #[(⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00254, maskMove9), (EN.Certificate.SharedKeys.v01055, maskMove14), (EN.Certificate.SharedKeys.v01389, maskMove12), (EN.Certificate.SharedKeys.v01918, maskMove15), (EN.Certificate.SharedKeys.v02182, maskMove13), (EN.Certificate.SharedKeys.v02546, maskMove5), (EN.Certificate.SharedKeys.v02752, maskMove6), (EN.Certificate.SharedKeys.v02757, maskMove7), (EN.Certificate.SharedKeys.v03077, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1411207) 33554432, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01063, maskMove16), (EN.Certificate.SharedKeys.v03938, maskMove17), (EN.Certificate.SharedKeys.v04239, maskMove18), (EN.Certificate.SharedKeys.v05152, maskMove19), (EN.Certificate.SharedKeys.v05851, maskMove20), (EN.Certificate.SharedKeys.v05981, maskMove21), (EN.Certificate.SharedKeys.v06278, maskMove22), (EN.Certificate.SharedKeys.v08564, maskMove23), (EN.Certificate.SharedKeys.v08755, maskMove24), (EN.Certificate.SharedKeys.v05463, maskMove25), (EN.Certificate.SharedKeys.v06322, maskMove26), (EN.Certificate.SharedKeys.v08288, maskMove27), (EN.Certificate.SharedKeys.v08791, maskMove28), (EN.Certificate.SharedKeys.v09596, maskMove29), (EN.Certificate.SharedKeys.v09726, maskMove30), (EN.Certificate.SharedKeys.v10018, maskMove31), (EN.Certificate.SharedKeys.v10198, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-6097367) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01054, maskMove16), (EN.Certificate.SharedKeys.v04984, maskMove33), (EN.Certificate.SharedKeys.v06015, maskMove34), (EN.Certificate.SharedKeys.v05463, maskMove25), (EN.Certificate.SharedKeys.v06322, maskMove26), (EN.Certificate.SharedKeys.v07069, maskMove35), (EN.Certificate.SharedKeys.v08584, maskMove36), (EN.Certificate.SharedKeys.v08288, maskMove27), (EN.Certificate.SharedKeys.v08791, maskMove28), (EN.Certificate.SharedKeys.v09507, maskMove37), (EN.Certificate.SharedKeys.v09561, maskMove38), (EN.Certificate.SharedKeys.v09596, maskMove29), (EN.Certificate.SharedKeys.v09726, maskMove30), (EN.Certificate.SharedKeys.v09778, maskMove39), (EN.Certificate.SharedKeys.v10003, maskMove40), (EN.Certificate.SharedKeys.v10018, maskMove31), (EN.Certificate.SharedKeys.v10198, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-11384863) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 122, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01068, maskMove16), (EN.Certificate.SharedKeys.v03917, maskMove41), (EN.Certificate.SharedKeys.v04239, maskMove18), (EN.Certificate.SharedKeys.v05095, maskMove42), (EN.Certificate.SharedKeys.v05851, maskMove20), (EN.Certificate.SharedKeys.v05429, maskMove43), (EN.Certificate.SharedKeys.v06278, maskMove22), (EN.Certificate.SharedKeys.v08268, maskMove44), (EN.Certificate.SharedKeys.v08755, maskMove24), (EN.Certificate.SharedKeys.v06015, maskMove34), (EN.Certificate.SharedKeys.v06322, maskMove26), (EN.Certificate.SharedKeys.v08584, maskMove36), (EN.Certificate.SharedKeys.v08791, maskMove28), (EN.Certificate.SharedKeys.v09561, maskMove38), (EN.Certificate.SharedKeys.v09726, maskMove30), (EN.Certificate.SharedKeys.v10003, maskMove40), (EN.Certificate.SharedKeys.v10198, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4367563) 67108864, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01059, maskMove16), (EN.Certificate.SharedKeys.v04722, maskMove45), (EN.Certificate.SharedKeys.v05095, maskMove42), (EN.Certificate.SharedKeys.v05152, maskMove19), (EN.Certificate.SharedKeys.v05851, maskMove20), (EN.Certificate.SharedKeys.v07027, maskMove46), (EN.Certificate.SharedKeys.v08268, maskMove44), (EN.Certificate.SharedKeys.v08564, maskMove23), (EN.Certificate.SharedKeys.v08755, maskMove24), (EN.Certificate.SharedKeys.v07069, maskMove35), (EN.Certificate.SharedKeys.v08584, maskMove36), (EN.Certificate.SharedKeys.v08288, maskMove27), (EN.Certificate.SharedKeys.v08791, maskMove28), (EN.Certificate.SharedKeys.v09778, maskMove39), (EN.Certificate.SharedKeys.v10003, maskMove40), (EN.Certificate.SharedKeys.v10018, maskMove31), (EN.Certificate.SharedKeys.v10198, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-86811) 1048576, #[(⟨5, 58, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01056, maskMove16), (EN.Certificate.SharedKeys.v04951, maskMove47), (EN.Certificate.SharedKeys.v05429, maskMove43), (EN.Certificate.SharedKeys.v05981, maskMove21), (EN.Certificate.SharedKeys.v06278, maskMove22), (EN.Certificate.SharedKeys.v07027, maskMove46), (EN.Certificate.SharedKeys.v08268, maskMove44), (EN.Certificate.SharedKeys.v08564, maskMove23), (EN.Certificate.SharedKeys.v08755, maskMove24), (EN.Certificate.SharedKeys.v09507, maskMove37), (EN.Certificate.SharedKeys.v09561, maskMove38), (EN.Certificate.SharedKeys.v09596, maskMove29), (EN.Certificate.SharedKeys.v09726, maskMove30), (EN.Certificate.SharedKeys.v09778, maskMove39), (EN.Certificate.SharedKeys.v10003, maskMove40), (EN.Certificate.SharedKeys.v10018, maskMove31), (EN.Certificate.SharedKeys.v10198, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (2553307) 67108864, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04985, maskMove48), (EN.Certificate.SharedKeys.v16253, maskMove49), (EN.Certificate.SharedKeys.v16910, maskMove50), (EN.Certificate.SharedKeys.v17023, maskMove51), (EN.Certificate.SharedKeys.v18451, maskMove52), (EN.Certificate.SharedKeys.v18007, maskMove53), (EN.Certificate.SharedKeys.v18463, maskMove54), (EN.Certificate.SharedKeys.v21914, maskMove55), (EN.Certificate.SharedKeys.v22542, maskMove56), (EN.Certificate.SharedKeys.v18209, maskMove57), (EN.Certificate.SharedKeys.v22162, maskMove58), (EN.Certificate.SharedKeys.v19035, maskMove59), (EN.Certificate.SharedKeys.v22729, maskMove60), (EN.Certificate.SharedKeys.v25631, maskMove61), (EN.Certificate.SharedKeys.v25761, maskMove62), (EN.Certificate.SharedKeys.v26004, maskMove63), (EN.Certificate.SharedKeys.v26568, maskMove64), (EN.Certificate.SharedKeys.v22044, maskMove65), (EN.Certificate.SharedKeys.v22173, maskMove66), (EN.Certificate.SharedKeys.v24687, maskMove67), (EN.Certificate.SharedKeys.v25776, maskMove68), (EN.Certificate.SharedKeys.v22673, maskMove69), (EN.Certificate.SharedKeys.v22747, maskMove70), (EN.Certificate.SharedKeys.v26540, maskMove71), (EN.Certificate.SharedKeys.v26595, maskMove72), (EN.Certificate.SharedKeys.v27413, maskMove73), (EN.Certificate.SharedKeys.v27442, maskMove74), (EN.Certificate.SharedKeys.v27503, maskMove75), (EN.Certificate.SharedKeys.v27603, maskMove76), (EN.Certificate.SharedKeys.v27553, maskMove77), (EN.Certificate.SharedKeys.v27608, maskMove78), (EN.Certificate.SharedKeys.v27683, maskMove79), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-20315) 4194304, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04984, maskMove48), (EN.Certificate.SharedKeys.v16258, maskMove81), (EN.Certificate.SharedKeys.v16910, maskMove50), (EN.Certificate.SharedKeys.v18014, maskMove82), (EN.Certificate.SharedKeys.v18451, maskMove52), (EN.Certificate.SharedKeys.v17030, maskMove83), (EN.Certificate.SharedKeys.v18463, maskMove54), (EN.Certificate.SharedKeys.v21921, maskMove84), (EN.Certificate.SharedKeys.v22542, maskMove56), (EN.Certificate.SharedKeys.v22036, maskMove85), (EN.Certificate.SharedKeys.v22162, maskMove58), (EN.Certificate.SharedKeys.v22662, maskMove86), (EN.Certificate.SharedKeys.v22729, maskMove60), (EN.Certificate.SharedKeys.v24706, maskMove87), (EN.Certificate.SharedKeys.v25761, maskMove62), (EN.Certificate.SharedKeys.v26513, maskMove88), (EN.Certificate.SharedKeys.v26568, maskMove64), (EN.Certificate.SharedKeys.v18213, maskMove89), (EN.Certificate.SharedKeys.v22173, maskMove66), (EN.Certificate.SharedKeys.v25635, maskMove90), (EN.Certificate.SharedKeys.v25776, maskMove68), (EN.Certificate.SharedKeys.v19049, maskMove91), (EN.Certificate.SharedKeys.v22747, maskMove70), (EN.Certificate.SharedKeys.v26025, maskMove92), (EN.Certificate.SharedKeys.v26595, maskMove72), (EN.Certificate.SharedKeys.v27418, maskMove93), (EN.Certificate.SharedKeys.v27442, maskMove74), (EN.Certificate.SharedKeys.v27548, maskMove94), (EN.Certificate.SharedKeys.v27603, maskMove76), (EN.Certificate.SharedKeys.v27508, maskMove95), (EN.Certificate.SharedKeys.v27608, maskMove78), (EN.Certificate.SharedKeys.v27688, maskMove96), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-252345) 33554432, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04983, maskMove48), (EN.Certificate.SharedKeys.v16682, maskMove97), (EN.Certificate.SharedKeys.v17023, maskMove51), (EN.Certificate.SharedKeys.v18014, maskMove82), (EN.Certificate.SharedKeys.v18451, maskMove52), (EN.Certificate.SharedKeys.v21794, maskMove98), (EN.Certificate.SharedKeys.v21914, maskMove55), (EN.Certificate.SharedKeys.v21921, maskMove84), (EN.Certificate.SharedKeys.v22542, maskMove56), (EN.Certificate.SharedKeys.v18927, maskMove99), (EN.Certificate.SharedKeys.v19035, maskMove59), (EN.Certificate.SharedKeys.v22662, maskMove86), (EN.Certificate.SharedKeys.v22729, maskMove60), (EN.Certificate.SharedKeys.v25967, maskMove100), (EN.Certificate.SharedKeys.v26004, maskMove63), (EN.Certificate.SharedKeys.v26513, maskMove88), (EN.Certificate.SharedKeys.v26568, maskMove64), (EN.Certificate.SharedKeys.v24469, maskMove101), (EN.Certificate.SharedKeys.v24687, maskMove67), (EN.Certificate.SharedKeys.v25635, maskMove90), (EN.Certificate.SharedKeys.v25776, maskMove68), (EN.Certificate.SharedKeys.v25980, maskMove102), (EN.Certificate.SharedKeys.v26540, maskMove71), (EN.Certificate.SharedKeys.v26025, maskMove92), (EN.Certificate.SharedKeys.v26595, maskMove72), (EN.Certificate.SharedKeys.v27457, maskMove103), (EN.Certificate.SharedKeys.v27503, maskMove75), (EN.Certificate.SharedKeys.v27548, maskMove94), (EN.Certificate.SharedKeys.v27603, maskMove76), (EN.Certificate.SharedKeys.v27633, maskMove104), (EN.Certificate.SharedKeys.v27683, maskMove79), (EN.Certificate.SharedKeys.v27688, maskMove96), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1241591) 33554432, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04982, maskMove48), (EN.Certificate.SharedKeys.v16683, maskMove105), (EN.Certificate.SharedKeys.v18007, maskMove53), (EN.Certificate.SharedKeys.v17030, maskMove83), (EN.Certificate.SharedKeys.v18463, maskMove54), (EN.Certificate.SharedKeys.v21794, maskMove98), (EN.Certificate.SharedKeys.v21914, maskMove55), (EN.Certificate.SharedKeys.v21921, maskMove84), (EN.Certificate.SharedKeys.v22542, maskMove56), (EN.Certificate.SharedKeys.v24472, maskMove106), (EN.Certificate.SharedKeys.v25631, maskMove61), (EN.Certificate.SharedKeys.v24706, maskMove87), (EN.Certificate.SharedKeys.v25761, maskMove62), (EN.Certificate.SharedKeys.v25967, maskMove100), (EN.Certificate.SharedKeys.v26004, maskMove63), (EN.Certificate.SharedKeys.v26513, maskMove88), (EN.Certificate.SharedKeys.v26568, maskMove64), (EN.Certificate.SharedKeys.v18935, maskMove107), (EN.Certificate.SharedKeys.v22673, maskMove69), (EN.Certificate.SharedKeys.v19049, maskMove91), (EN.Certificate.SharedKeys.v22747, maskMove70), (EN.Certificate.SharedKeys.v25980, maskMove102), (EN.Certificate.SharedKeys.v26540, maskMove71), (EN.Certificate.SharedKeys.v26025, maskMove92), (EN.Certificate.SharedKeys.v26595, maskMove72), (EN.Certificate.SharedKeys.v27459, maskMove108), (EN.Certificate.SharedKeys.v27553, maskMove77), (EN.Certificate.SharedKeys.v27508, maskMove95), (EN.Certificate.SharedKeys.v27608, maskMove78), (EN.Certificate.SharedKeys.v27633, maskMove104), (EN.Certificate.SharedKeys.v27683, maskMove79), (EN.Certificate.SharedKeys.v27688, maskMove96), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-593039) 33554432, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6824, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04981, maskMove48), (EN.Certificate.SharedKeys.v17972, maskMove109), (EN.Certificate.SharedKeys.v18209, maskMove57), (EN.Certificate.SharedKeys.v22036, maskMove85), (EN.Certificate.SharedKeys.v22162, maskMove58), (EN.Certificate.SharedKeys.v18927, maskMove99), (EN.Certificate.SharedKeys.v19035, maskMove59), (EN.Certificate.SharedKeys.v22662, maskMove86), (EN.Certificate.SharedKeys.v22729, maskMove60), (EN.Certificate.SharedKeys.v24472, maskMove106), (EN.Certificate.SharedKeys.v25631, maskMove61), (EN.Certificate.SharedKeys.v24706, maskMove87), (EN.Certificate.SharedKeys.v25761, maskMove62), (EN.Certificate.SharedKeys.v25967, maskMove100), (EN.Certificate.SharedKeys.v26004, maskMove63), (EN.Certificate.SharedKeys.v26513, maskMove88), (EN.Certificate.SharedKeys.v26568, maskMove64), (EN.Certificate.SharedKeys.v27397, maskMove110), (EN.Certificate.SharedKeys.v27413, maskMove73), (EN.Certificate.SharedKeys.v27418, maskMove93), (EN.Certificate.SharedKeys.v27442, maskMove74), (EN.Certificate.SharedKeys.v27457, maskMove103), (EN.Certificate.SharedKeys.v27503, maskMove75), (EN.Certificate.SharedKeys.v27548, maskMove94), (EN.Certificate.SharedKeys.v27603, maskMove76), (EN.Certificate.SharedKeys.v27459, maskMove108), (EN.Certificate.SharedKeys.v27553, maskMove77), (EN.Certificate.SharedKeys.v27508, maskMove95), (EN.Certificate.SharedKeys.v27608, maskMove78), (EN.Certificate.SharedKeys.v27633, maskMove104), (EN.Certificate.SharedKeys.v27683, maskMove79), (EN.Certificate.SharedKeys.v27688, maskMove96), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨692, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4136055) 67108864, #[(⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04980, maskMove48), (EN.Certificate.SharedKeys.v17967, maskMove111), (EN.Certificate.SharedKeys.v22044, maskMove65), (EN.Certificate.SharedKeys.v18213, maskMove89), (EN.Certificate.SharedKeys.v22173, maskMove66), (EN.Certificate.SharedKeys.v24469, maskMove101), (EN.Certificate.SharedKeys.v24687, maskMove67), (EN.Certificate.SharedKeys.v25635, maskMove90), (EN.Certificate.SharedKeys.v25776, maskMove68), (EN.Certificate.SharedKeys.v18935, maskMove107), (EN.Certificate.SharedKeys.v22673, maskMove69), (EN.Certificate.SharedKeys.v19049, maskMove91), (EN.Certificate.SharedKeys.v22747, maskMove70), (EN.Certificate.SharedKeys.v25980, maskMove102), (EN.Certificate.SharedKeys.v26540, maskMove71), (EN.Certificate.SharedKeys.v26025, maskMove92), (EN.Certificate.SharedKeys.v26595, maskMove72), (EN.Certificate.SharedKeys.v27397, maskMove110), (EN.Certificate.SharedKeys.v27413, maskMove73), (EN.Certificate.SharedKeys.v27418, maskMove93), (EN.Certificate.SharedKeys.v27442, maskMove74), (EN.Certificate.SharedKeys.v27457, maskMove103), (EN.Certificate.SharedKeys.v27503, maskMove75), (EN.Certificate.SharedKeys.v27548, maskMove94), (EN.Certificate.SharedKeys.v27603, maskMove76), (EN.Certificate.SharedKeys.v27459, maskMove108), (EN.Certificate.SharedKeys.v27553, maskMove77), (EN.Certificate.SharedKeys.v27508, maskMove95), (EN.Certificate.SharedKeys.v27608, maskMove78), (EN.Certificate.SharedKeys.v27633, maskMove104), (EN.Certificate.SharedKeys.v27683, maskMove79), (EN.Certificate.SharedKeys.v27688, maskMove96), (EN.Certificate.SharedKeys.v27724, maskMove80)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, maskMove112), (EN.Certificate.SharedKeys.v00031, maskMove113), (EN.Certificate.SharedKeys.v00084, maskMove114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows04640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-670729) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00019, maskMove0), (EN.Certificate.SharedKeys.v00226, maskMove1), (EN.Certificate.SharedKeys.v00403, maskMove2), (EN.Certificate.SharedKeys.v00475, maskMove3), (EN.Certificate.SharedKeys.v00580, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1258231) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00022, maskMove0), (EN.Certificate.SharedKeys.v00168, maskMove5), (EN.Certificate.SharedKeys.v00280, maskMove6), (EN.Certificate.SharedKeys.v00475, maskMove3), (EN.Certificate.SharedKeys.v00580, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, maskMove0), (EN.Certificate.SharedKeys.v00120, maskMove7), (EN.Certificate.SharedKeys.v00280, maskMove6), (EN.Certificate.SharedKeys.v00403, maskMove2), (EN.Certificate.SharedKeys.v00580, maskMove4)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (142559) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00166, maskMove8), (EN.Certificate.SharedKeys.v01008, maskMove9), (EN.Certificate.SharedKeys.v01283, maskMove10), (EN.Certificate.SharedKeys.v01836, maskMove11), (EN.Certificate.SharedKeys.v02032, maskMove12), (EN.Certificate.SharedKeys.v02519, maskMove13), (EN.Certificate.SharedKeys.v02627, maskMove14), (EN.Certificate.SharedKeys.v02627, maskMove15), (EN.Certificate.SharedKeys.v03024, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (142559) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00166, maskMove8), (EN.Certificate.SharedKeys.v01008, maskMove9), (EN.Certificate.SharedKeys.v01283, maskMove10), (EN.Certificate.SharedKeys.v01836, maskMove11), (EN.Certificate.SharedKeys.v02032, maskMove12), (EN.Certificate.SharedKeys.v02519, maskMove13), (EN.Certificate.SharedKeys.v02627, maskMove14), (EN.Certificate.SharedKeys.v02627, maskMove15), (EN.Certificate.SharedKeys.v03024, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (27295) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00171, maskMove8), (EN.Certificate.SharedKeys.v00754, maskMove17), (EN.Certificate.SharedKeys.v01110, maskMove18), (EN.Certificate.SharedKeys.v01283, maskMove10), (EN.Certificate.SharedKeys.v02032, maskMove12), (EN.Certificate.SharedKeys.v01836, maskMove19), (EN.Certificate.SharedKeys.v02032, maskMove20), (EN.Certificate.SharedKeys.v02627, maskMove14), (EN.Certificate.SharedKeys.v03024, maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (27295) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00171, maskMove8), (EN.Certificate.SharedKeys.v00754, maskMove17), (EN.Certificate.SharedKeys.v01110, maskMove18), (EN.Certificate.SharedKeys.v01283, maskMove10), (EN.Certificate.SharedKeys.v02032, maskMove12), (EN.Certificate.SharedKeys.v01836, maskMove19), (EN.Certificate.SharedKeys.v02032, maskMove20), (EN.Certificate.SharedKeys.v02627, maskMove14), (EN.Certificate.SharedKeys.v03024, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-35305) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00226, maskMove21), (EN.Certificate.SharedKeys.v00864, maskMove22), (EN.Certificate.SharedKeys.v01239, maskMove18), (EN.Certificate.SharedKeys.v01902, maskMove23), (EN.Certificate.SharedKeys.v02150, maskMove12), (EN.Certificate.SharedKeys.v01419, maskMove24), (EN.Certificate.SharedKeys.v02242, maskMove20), (EN.Certificate.SharedKeys.v02775, maskMove25), (EN.Certificate.SharedKeys.v03056, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-215893) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00236, maskMove21), (EN.Certificate.SharedKeys.v00805, maskMove26), (EN.Certificate.SharedKeys.v01239, maskMove18), (EN.Certificate.SharedKeys.v01373, maskMove10), (EN.Certificate.SharedKeys.v02150, maskMove12), (EN.Certificate.SharedKeys.v01960, maskMove27), (EN.Certificate.SharedKeys.v02242, maskMove20), (EN.Certificate.SharedKeys.v02718, maskMove14), (EN.Certificate.SharedKeys.v03056, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4869337) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00217, maskMove21), (EN.Certificate.SharedKeys.v01012, maskMove28), (EN.Certificate.SharedKeys.v01960, maskMove27), (EN.Certificate.SharedKeys.v01419, maskMove24), (EN.Certificate.SharedKeys.v02242, maskMove20), (EN.Certificate.SharedKeys.v02516, maskMove29), (EN.Certificate.SharedKeys.v02718, maskMove14), (EN.Certificate.SharedKeys.v02775, maskMove25), (EN.Certificate.SharedKeys.v03056, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2340943) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00220, maskMove21), (EN.Certificate.SharedKeys.v01074, maskMove9), (EN.Certificate.SharedKeys.v01373, maskMove10), (EN.Certificate.SharedKeys.v01902, maskMove23), (EN.Certificate.SharedKeys.v02150, maskMove12), (EN.Certificate.SharedKeys.v02516, maskMove29), (EN.Certificate.SharedKeys.v02718, maskMove14), (EN.Certificate.SharedKeys.v02775, maskMove25), (EN.Certificate.SharedKeys.v03056, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1676575) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00999, maskMove30), (EN.Certificate.SharedKeys.v04989, maskMove31), (EN.Certificate.SharedKeys.v06054, maskMove32), (EN.Certificate.SharedKeys.v05482, maskMove33), (EN.Certificate.SharedKeys.v06385, maskMove34), (EN.Certificate.SharedKeys.v07042, maskMove35), (EN.Certificate.SharedKeys.v08618, maskMove36), (EN.Certificate.SharedKeys.v08317, maskMove37), (EN.Certificate.SharedKeys.v08889, maskMove38), (EN.Certificate.SharedKeys.v09493, maskMove39), (EN.Certificate.SharedKeys.v09535, maskMove40), (EN.Certificate.SharedKeys.v09602, maskMove41), (EN.Certificate.SharedKeys.v09707, maskMove42), (EN.Certificate.SharedKeys.v09762, maskMove43), (EN.Certificate.SharedKeys.v09982, maskMove44), (EN.Certificate.SharedKeys.v10032, maskMove45), (EN.Certificate.SharedKeys.v10179, maskMove46)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-492237) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01008, maskMove30), (EN.Certificate.SharedKeys.v03951, maskMove47), (EN.Certificate.SharedKeys.v04210, maskMove48), (EN.Certificate.SharedKeys.v05173, maskMove49), (EN.Certificate.SharedKeys.v05822, maskMove50), (EN.Certificate.SharedKeys.v05969, maskMove51), (EN.Certificate.SharedKeys.v06257, maskMove52), (EN.Certificate.SharedKeys.v08539, maskMove53), (EN.Certificate.SharedKeys.v08713, maskMove54), (EN.Certificate.SharedKeys.v05482, maskMove33), (EN.Certificate.SharedKeys.v06385, maskMove34), (EN.Certificate.SharedKeys.v08317, maskMove37), (EN.Certificate.SharedKeys.v08889, maskMove38), (EN.Certificate.SharedKeys.v09602, maskMove41), (EN.Certificate.SharedKeys.v09707, maskMove42), (EN.Certificate.SharedKeys.v10032, maskMove45), (EN.Certificate.SharedKeys.v10179, maskMove46)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (181819) 8388608, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01004, maskMove30), (EN.Certificate.SharedKeys.v04696, maskMove55), (EN.Certificate.SharedKeys.v05067, maskMove56), (EN.Certificate.SharedKeys.v05173, maskMove49), (EN.Certificate.SharedKeys.v05822, maskMove50), (EN.Certificate.SharedKeys.v07013, maskMove57), (EN.Certificate.SharedKeys.v08228, maskMove58), (EN.Certificate.SharedKeys.v08539, maskMove53), (EN.Certificate.SharedKeys.v08713, maskMove54), (EN.Certificate.SharedKeys.v07042, maskMove35), (EN.Certificate.SharedKeys.v08618, maskMove36), (EN.Certificate.SharedKeys.v08317, maskMove37), (EN.Certificate.SharedKeys.v08889, maskMove38), (EN.Certificate.SharedKeys.v09762, maskMove43), (EN.Certificate.SharedKeys.v09982, maskMove44), (EN.Certificate.SharedKeys.v10032, maskMove45), (EN.Certificate.SharedKeys.v10179, maskMove46)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-656297) 8388608, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01013, maskMove30), (EN.Certificate.SharedKeys.v03898, maskMove59), (EN.Certificate.SharedKeys.v04210, maskMove48), (EN.Certificate.SharedKeys.v05067, maskMove56), (EN.Certificate.SharedKeys.v05822, maskMove50), (EN.Certificate.SharedKeys.v05410, maskMove60), (EN.Certificate.SharedKeys.v06257, maskMove52), (EN.Certificate.SharedKeys.v08228, maskMove58), (EN.Certificate.SharedKeys.v08713, maskMove54), (EN.Certificate.SharedKeys.v06054, maskMove32), (EN.Certificate.SharedKeys.v06385, maskMove34), (EN.Certificate.SharedKeys.v08618, maskMove36), (EN.Certificate.SharedKeys.v08889, maskMove38), (EN.Certificate.SharedKeys.v09535, maskMove40), (EN.Certificate.SharedKeys.v09707, maskMove42), (EN.Certificate.SharedKeys.v09982, maskMove44), (EN.Certificate.SharedKeys.v10179, maskMove46)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-367445) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01001, maskMove30), (EN.Certificate.SharedKeys.v04937, maskMove61), (EN.Certificate.SharedKeys.v05410, maskMove60), (EN.Certificate.SharedKeys.v05969, maskMove51), (EN.Certificate.SharedKeys.v06257, maskMove52), (EN.Certificate.SharedKeys.v07013, maskMove57), (EN.Certificate.SharedKeys.v08228, maskMove58), (EN.Certificate.SharedKeys.v08539, maskMove53), (EN.Certificate.SharedKeys.v08713, maskMove54), (EN.Certificate.SharedKeys.v09493, maskMove39), (EN.Certificate.SharedKeys.v09535, maskMove40), (EN.Certificate.SharedKeys.v09602, maskMove41), (EN.Certificate.SharedKeys.v09707, maskMove42), (EN.Certificate.SharedKeys.v09762, maskMove43), (EN.Certificate.SharedKeys.v09982, maskMove44), (EN.Certificate.SharedKeys.v10032, maskMove45), (EN.Certificate.SharedKeys.v10179, maskMove46)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04656
end
