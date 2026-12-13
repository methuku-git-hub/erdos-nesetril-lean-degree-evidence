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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 692
  destination := 692
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2420
  destination := 2420
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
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
  source := 18804
  destination := 2936
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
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
  source := 133492
  destination := 6826
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  source := 149876
  destination := 39532
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 526708
  destination := 6840
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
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
  source := 543092
  destination := 7092
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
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
  source := 657780
  destination := 43814
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  source := 674164
  destination := 43889
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1050996
  destination := 39536
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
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
  source := 1067380
  destination := 42220
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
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
  source := 1182068
  destination := 39664
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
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
  source := 1198452
  destination := 44008
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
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
  source := 1575284
  destination := 44337
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1591668
  destination := 44341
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
  source := 1706356
  destination := 44342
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
  source := 1722740
  destination := 44349
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 19796
  destination := 6826
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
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
  source := 150868
  destination := 39532
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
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
  source := 544084
  destination := 39664
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 675156
  destination := 44008
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1068372
  destination := 43814
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1199444
  destination := 43889
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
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
  source := 1592660
  destination := 44342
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
  source := 1723732
  destination := 44349
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526676
  destination := 6824
  witness := ⟨#[1, 4, 2, 3, 0, 5, 6], #[4, 0, 2, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 527700
  destination := 39536
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 658772
  destination := 42220
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575252
  destination := 44336
  witness := ⟨#[2, 6, 0, 5, 1, 3, 4], #[2, 4, 0, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1576276
  destination := 44337
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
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
  source := 1707348
  destination := 44341
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-882669) 67108864, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04989, maskMove0), (EN.Certificate.SharedKeys.v16259, maskMove1), (EN.Certificate.SharedKeys.v16911, maskMove2), (EN.Certificate.SharedKeys.v17028, maskMove3), (EN.Certificate.SharedKeys.v18466, maskMove4), (EN.Certificate.SharedKeys.v18016, maskMove5), (EN.Certificate.SharedKeys.v18466, maskMove6), (EN.Certificate.SharedKeys.v21923, maskMove7), (EN.Certificate.SharedKeys.v22546, maskMove8), (EN.Certificate.SharedKeys.v18214, maskMove9), (EN.Certificate.SharedKeys.v22171, maskMove10), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v25639, maskMove13), (EN.Certificate.SharedKeys.v25782, maskMove14), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v22043, maskMove17), (EN.Certificate.SharedKeys.v22171, maskMove18), (EN.Certificate.SharedKeys.v24705, maskMove19), (EN.Certificate.SharedKeys.v25782, maskMove20), (EN.Certificate.SharedKeys.v22671, maskMove21), (EN.Certificate.SharedKeys.v22744, maskMove22), (EN.Certificate.SharedKeys.v26541, maskMove23), (EN.Certificate.SharedKeys.v26596, maskMove24), (EN.Certificate.SharedKeys.v27417, maskMove25), (EN.Certificate.SharedKeys.v27443, maskMove26), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27554, maskMove29), (EN.Certificate.SharedKeys.v27609, maskMove30), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-882669) 67108864, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04989, maskMove0), (EN.Certificate.SharedKeys.v16259, maskMove1), (EN.Certificate.SharedKeys.v16911, maskMove2), (EN.Certificate.SharedKeys.v17028, maskMove3), (EN.Certificate.SharedKeys.v18466, maskMove4), (EN.Certificate.SharedKeys.v18016, maskMove5), (EN.Certificate.SharedKeys.v18466, maskMove6), (EN.Certificate.SharedKeys.v21923, maskMove7), (EN.Certificate.SharedKeys.v22546, maskMove8), (EN.Certificate.SharedKeys.v18214, maskMove9), (EN.Certificate.SharedKeys.v22171, maskMove10), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v25639, maskMove13), (EN.Certificate.SharedKeys.v25782, maskMove14), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v22043, maskMove17), (EN.Certificate.SharedKeys.v22171, maskMove18), (EN.Certificate.SharedKeys.v24705, maskMove19), (EN.Certificate.SharedKeys.v25782, maskMove20), (EN.Certificate.SharedKeys.v22671, maskMove21), (EN.Certificate.SharedKeys.v22744, maskMove22), (EN.Certificate.SharedKeys.v26541, maskMove23), (EN.Certificate.SharedKeys.v26596, maskMove24), (EN.Certificate.SharedKeys.v27417, maskMove25), (EN.Certificate.SharedKeys.v27443, maskMove26), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27554, maskMove29), (EN.Certificate.SharedKeys.v27609, maskMove30), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (276083) 16777216, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04988, maskMove0), (EN.Certificate.SharedKeys.v16679, maskMove33), (EN.Certificate.SharedKeys.v17028, maskMove3), (EN.Certificate.SharedKeys.v18016, maskMove34), (EN.Certificate.SharedKeys.v18466, maskMove4), (EN.Certificate.SharedKeys.v21797, maskMove35), (EN.Certificate.SharedKeys.v21923, maskMove7), (EN.Certificate.SharedKeys.v21923, maskMove36), (EN.Certificate.SharedKeys.v22546, maskMove8), (EN.Certificate.SharedKeys.v18934, maskMove37), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22671, maskMove38), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v25978, maskMove39), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26541, maskMove40), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v24467, maskMove41), (EN.Certificate.SharedKeys.v24705, maskMove19), (EN.Certificate.SharedKeys.v25639, maskMove42), (EN.Certificate.SharedKeys.v25782, maskMove20), (EN.Certificate.SharedKeys.v25978, maskMove43), (EN.Certificate.SharedKeys.v26541, maskMove23), (EN.Certificate.SharedKeys.v26024, maskMove44), (EN.Certificate.SharedKeys.v26596, maskMove24), (EN.Certificate.SharedKeys.v27456, maskMove45), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27554, maskMove46), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27634, maskMove47), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27689, maskMove48), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (276083) 16777216, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39524, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39658, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04988, maskMove0), (EN.Certificate.SharedKeys.v16679, maskMove33), (EN.Certificate.SharedKeys.v17028, maskMove3), (EN.Certificate.SharedKeys.v18016, maskMove34), (EN.Certificate.SharedKeys.v18466, maskMove4), (EN.Certificate.SharedKeys.v21797, maskMove35), (EN.Certificate.SharedKeys.v21923, maskMove7), (EN.Certificate.SharedKeys.v21923, maskMove36), (EN.Certificate.SharedKeys.v22546, maskMove8), (EN.Certificate.SharedKeys.v18934, maskMove37), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22671, maskMove38), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v25978, maskMove39), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26541, maskMove40), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v24467, maskMove41), (EN.Certificate.SharedKeys.v24705, maskMove19), (EN.Certificate.SharedKeys.v25639, maskMove42), (EN.Certificate.SharedKeys.v25782, maskMove20), (EN.Certificate.SharedKeys.v25978, maskMove43), (EN.Certificate.SharedKeys.v26541, maskMove23), (EN.Certificate.SharedKeys.v26024, maskMove44), (EN.Certificate.SharedKeys.v26596, maskMove24), (EN.Certificate.SharedKeys.v27456, maskMove45), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27554, maskMove46), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27634, maskMove47), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27689, maskMove48), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-120701) 67108864, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04987, maskMove0), (EN.Certificate.SharedKeys.v17973, maskMove49), (EN.Certificate.SharedKeys.v18214, maskMove9), (EN.Certificate.SharedKeys.v22043, maskMove50), (EN.Certificate.SharedKeys.v22171, maskMove10), (EN.Certificate.SharedKeys.v18934, maskMove37), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22671, maskMove38), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v24467, maskMove51), (EN.Certificate.SharedKeys.v25639, maskMove13), (EN.Certificate.SharedKeys.v24705, maskMove52), (EN.Certificate.SharedKeys.v25782, maskMove14), (EN.Certificate.SharedKeys.v25978, maskMove39), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26541, maskMove40), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v27394, maskMove53), (EN.Certificate.SharedKeys.v27417, maskMove25), (EN.Certificate.SharedKeys.v27417, maskMove54), (EN.Certificate.SharedKeys.v27443, maskMove26), (EN.Certificate.SharedKeys.v27456, maskMove45), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27554, maskMove46), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27456, maskMove55), (EN.Certificate.SharedKeys.v27554, maskMove29), (EN.Certificate.SharedKeys.v27509, maskMove56), (EN.Certificate.SharedKeys.v27609, maskMove30), (EN.Certificate.SharedKeys.v27634, maskMove47), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27689, maskMove48), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨692, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-120701) 67108864, #[(⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6824, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44336, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04987, maskMove0), (EN.Certificate.SharedKeys.v17973, maskMove49), (EN.Certificate.SharedKeys.v18214, maskMove9), (EN.Certificate.SharedKeys.v22043, maskMove50), (EN.Certificate.SharedKeys.v22171, maskMove10), (EN.Certificate.SharedKeys.v18934, maskMove37), (EN.Certificate.SharedKeys.v19047, maskMove11), (EN.Certificate.SharedKeys.v22671, maskMove38), (EN.Certificate.SharedKeys.v22744, maskMove12), (EN.Certificate.SharedKeys.v24467, maskMove51), (EN.Certificate.SharedKeys.v25639, maskMove13), (EN.Certificate.SharedKeys.v24705, maskMove52), (EN.Certificate.SharedKeys.v25782, maskMove14), (EN.Certificate.SharedKeys.v25978, maskMove39), (EN.Certificate.SharedKeys.v26024, maskMove15), (EN.Certificate.SharedKeys.v26541, maskMove40), (EN.Certificate.SharedKeys.v26596, maskMove16), (EN.Certificate.SharedKeys.v27394, maskMove53), (EN.Certificate.SharedKeys.v27417, maskMove25), (EN.Certificate.SharedKeys.v27417, maskMove54), (EN.Certificate.SharedKeys.v27443, maskMove26), (EN.Certificate.SharedKeys.v27456, maskMove45), (EN.Certificate.SharedKeys.v27509, maskMove27), (EN.Certificate.SharedKeys.v27554, maskMove46), (EN.Certificate.SharedKeys.v27609, maskMove28), (EN.Certificate.SharedKeys.v27456, maskMove55), (EN.Certificate.SharedKeys.v27554, maskMove29), (EN.Certificate.SharedKeys.v27509, maskMove56), (EN.Certificate.SharedKeys.v27609, maskMove30), (EN.Certificate.SharedKeys.v27634, maskMove47), (EN.Certificate.SharedKeys.v27689, maskMove31), (EN.Certificate.SharedKeys.v27689, maskMove48), (EN.Certificate.SharedKeys.v27725, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00692.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-612589) 33554432, #[(⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00488, maskMove57), (EN.Certificate.SharedKeys.v01290, maskMove58), (EN.Certificate.SharedKeys.v01707, maskMove59), (EN.Certificate.SharedKeys.v02564, maskMove60), (EN.Certificate.SharedKeys.v03107, maskMove61), (EN.Certificate.SharedKeys.v02637, maskMove62), (EN.Certificate.SharedKeys.v03230, maskMove63), (EN.Certificate.SharedKeys.v03107, maskMove64), (EN.Certificate.SharedKeys.v03611, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-612589) 33554432, #[(⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00488, maskMove57), (EN.Certificate.SharedKeys.v01290, maskMove58), (EN.Certificate.SharedKeys.v01707, maskMove59), (EN.Certificate.SharedKeys.v02564, maskMove60), (EN.Certificate.SharedKeys.v03107, maskMove61), (EN.Certificate.SharedKeys.v02637, maskMove62), (EN.Certificate.SharedKeys.v03230, maskMove63), (EN.Certificate.SharedKeys.v03107, maskMove64), (EN.Certificate.SharedKeys.v03611, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5721189) 67108864, #[(⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00487, maskMove57), (EN.Certificate.SharedKeys.v01422, maskMove66), (EN.Certificate.SharedKeys.v01707, maskMove59), (EN.Certificate.SharedKeys.v02637, maskMove67), (EN.Certificate.SharedKeys.v03107, maskMove61), (EN.Certificate.SharedKeys.v02778, maskMove68), (EN.Certificate.SharedKeys.v03230, maskMove63), (EN.Certificate.SharedKeys.v03230, maskMove69), (EN.Certificate.SharedKeys.v03611, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-5721189) 67108864, #[(⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00487, maskMove57), (EN.Certificate.SharedKeys.v01422, maskMove66), (EN.Certificate.SharedKeys.v01707, maskMove59), (EN.Certificate.SharedKeys.v02637, maskMove67), (EN.Certificate.SharedKeys.v03107, maskMove61), (EN.Certificate.SharedKeys.v02778, maskMove68), (EN.Certificate.SharedKeys.v03230, maskMove63), (EN.Certificate.SharedKeys.v03230, maskMove69), (EN.Certificate.SharedKeys.v03611, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (18385) 8388608, #[(⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01281, maskMove58), (EN.Certificate.SharedKeys.v04993, maskMove70), (EN.Certificate.SharedKeys.v05495, maskMove71), (EN.Certificate.SharedKeys.v06211, maskMove72), (EN.Certificate.SharedKeys.v06659, maskMove73), (EN.Certificate.SharedKeys.v07412, maskMove74), (EN.Certificate.SharedKeys.v08342, maskMove75), (EN.Certificate.SharedKeys.v09091, maskMove76), (EN.Certificate.SharedKeys.v09220, maskMove77), (EN.Certificate.SharedKeys.v09746, maskMove78), (EN.Certificate.SharedKeys.v09858, maskMove79), (EN.Certificate.SharedKeys.v10278, maskMove80), (EN.Certificate.SharedKeys.v10477, maskMove81), (EN.Certificate.SharedKeys.v10932, maskMove82), (EN.Certificate.SharedKeys.v10998, maskMove83), (EN.Certificate.SharedKeys.v11199, maskMove84), (EN.Certificate.SharedKeys.v11424, maskMove85)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (194767) 33554432, #[(⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01290, maskMove58), (EN.Certificate.SharedKeys.v04071, maskMove86), (EN.Certificate.SharedKeys.v04321, maskMove87), (EN.Certificate.SharedKeys.v05495, maskMove71), (EN.Certificate.SharedKeys.v06659, maskMove73), (EN.Certificate.SharedKeys.v05542, maskMove88), (EN.Certificate.SharedKeys.v06712, maskMove89), (EN.Certificate.SharedKeys.v08342, maskMove75), (EN.Certificate.SharedKeys.v09220, maskMove77), (EN.Certificate.SharedKeys.v07248, maskMove90), (EN.Certificate.SharedKeys.v07783, maskMove91), (EN.Certificate.SharedKeys.v09858, maskMove79), (EN.Certificate.SharedKeys.v10477, maskMove81), (EN.Certificate.SharedKeys.v09906, maskMove92), (EN.Certificate.SharedKeys.v10532, maskMove93), (EN.Certificate.SharedKeys.v10998, maskMove83), (EN.Certificate.SharedKeys.v11424, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1539563) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01280, maskMove58), (EN.Certificate.SharedKeys.v05015, maskMove94), (EN.Certificate.SharedKeys.v05542, maskMove88), (EN.Certificate.SharedKeys.v06258, maskMove95), (EN.Certificate.SharedKeys.v06712, maskMove89), (EN.Certificate.SharedKeys.v07412, maskMove74), (EN.Certificate.SharedKeys.v08342, maskMove75), (EN.Certificate.SharedKeys.v09091, maskMove76), (EN.Certificate.SharedKeys.v09220, maskMove77), (EN.Certificate.SharedKeys.v09760, maskMove96), (EN.Certificate.SharedKeys.v09906, maskMove92), (EN.Certificate.SharedKeys.v10309, maskMove97), (EN.Certificate.SharedKeys.v10532, maskMove93), (EN.Certificate.SharedKeys.v10932, maskMove82), (EN.Certificate.SharedKeys.v10998, maskMove83), (EN.Certificate.SharedKeys.v11199, maskMove84), (EN.Certificate.SharedKeys.v11424, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1565481) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01285, maskMove58), (EN.Certificate.SharedKeys.v04213, maskMove98), (EN.Certificate.SharedKeys.v04321, maskMove87), (EN.Certificate.SharedKeys.v06211, maskMove72), (EN.Certificate.SharedKeys.v06659, maskMove73), (EN.Certificate.SharedKeys.v06258, maskMove95), (EN.Certificate.SharedKeys.v06712, maskMove89), (EN.Certificate.SharedKeys.v09091, maskMove76), (EN.Certificate.SharedKeys.v09220, maskMove77), (EN.Certificate.SharedKeys.v07596, maskMove99), (EN.Certificate.SharedKeys.v07783, maskMove91), (EN.Certificate.SharedKeys.v10278, maskMove80), (EN.Certificate.SharedKeys.v10477, maskMove81), (EN.Certificate.SharedKeys.v10309, maskMove97), (EN.Certificate.SharedKeys.v10532, maskMove93), (EN.Certificate.SharedKeys.v11199, maskMove84), (EN.Certificate.SharedKeys.v11424, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6537079) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01279, maskMove58), (EN.Certificate.SharedKeys.v07039, maskMove100), (EN.Certificate.SharedKeys.v07248, maskMove90), (EN.Certificate.SharedKeys.v07596, maskMove99), (EN.Certificate.SharedKeys.v07783, maskMove91), (EN.Certificate.SharedKeys.v09746, maskMove78), (EN.Certificate.SharedKeys.v09858, maskMove79), (EN.Certificate.SharedKeys.v10278, maskMove80), (EN.Certificate.SharedKeys.v10477, maskMove81), (EN.Certificate.SharedKeys.v09760, maskMove96), (EN.Certificate.SharedKeys.v09906, maskMove92), (EN.Certificate.SharedKeys.v10309, maskMove97), (EN.Certificate.SharedKeys.v10532, maskMove93), (EN.Certificate.SharedKeys.v10932, maskMove82), (EN.Certificate.SharedKeys.v10998, maskMove83), (EN.Certificate.SharedKeys.v11199, maskMove84), (EN.Certificate.SharedKeys.v11424, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1518979) 33554432, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04993, maskMove101), (EN.Certificate.SharedKeys.v16260, maskMove102), (EN.Certificate.SharedKeys.v16912, maskMove103), (EN.Certificate.SharedKeys.v17056, maskMove104), (EN.Certificate.SharedKeys.v18467, maskMove105), (EN.Certificate.SharedKeys.v18019, maskMove106), (EN.Certificate.SharedKeys.v18467, maskMove107), (EN.Certificate.SharedKeys.v21927, maskMove108), (EN.Certificate.SharedKeys.v22547, maskMove109), (EN.Certificate.SharedKeys.v18277, maskMove110), (EN.Certificate.SharedKeys.v22226, maskMove111), (EN.Certificate.SharedKeys.v19198, maskMove112), (EN.Certificate.SharedKeys.v22809, maskMove113), (EN.Certificate.SharedKeys.v25641, maskMove114), (EN.Certificate.SharedKeys.v25783, maskMove115), (EN.Certificate.SharedKeys.v26116, maskMove116), (EN.Certificate.SharedKeys.v26663, maskMove117), (EN.Certificate.SharedKeys.v22079, maskMove118), (EN.Certificate.SharedKeys.v22226, maskMove119), (EN.Certificate.SharedKeys.v24756, maskMove120), (EN.Certificate.SharedKeys.v25783, maskMove121), (EN.Certificate.SharedKeys.v22709, maskMove122), (EN.Certificate.SharedKeys.v22809, maskMove123), (EN.Certificate.SharedKeys.v26597, maskMove124), (EN.Certificate.SharedKeys.v26663, maskMove125), (EN.Certificate.SharedKeys.v27474, maskMove126), (EN.Certificate.SharedKeys.v27744, maskMove127), (EN.Certificate.SharedKeys.v27788, maskMove128), (EN.Certificate.SharedKeys.v27913, maskMove129), (EN.Certificate.SharedKeys.v27847, maskMove130), (EN.Certificate.SharedKeys.v27913, maskMove131), (EN.Certificate.SharedKeys.v28010, maskMove132), (EN.Certificate.SharedKeys.v28061, maskMove133)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 566
  destination := 62
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 822
  destination := 126
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 310
  destination := 62
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1518979) 33554432, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04993, maskMove0), (EN.Certificate.SharedKeys.v16260, maskMove1), (EN.Certificate.SharedKeys.v16912, maskMove2), (EN.Certificate.SharedKeys.v17056, maskMove3), (EN.Certificate.SharedKeys.v18467, maskMove4), (EN.Certificate.SharedKeys.v18019, maskMove5), (EN.Certificate.SharedKeys.v18467, maskMove6), (EN.Certificate.SharedKeys.v21927, maskMove7), (EN.Certificate.SharedKeys.v22547, maskMove8), (EN.Certificate.SharedKeys.v18277, maskMove9), (EN.Certificate.SharedKeys.v22226, maskMove10), (EN.Certificate.SharedKeys.v19198, maskMove11), (EN.Certificate.SharedKeys.v22809, maskMove12), (EN.Certificate.SharedKeys.v25641, maskMove13), (EN.Certificate.SharedKeys.v25783, maskMove14), (EN.Certificate.SharedKeys.v26116, maskMove15), (EN.Certificate.SharedKeys.v26663, maskMove16), (EN.Certificate.SharedKeys.v22079, maskMove17), (EN.Certificate.SharedKeys.v22226, maskMove18), (EN.Certificate.SharedKeys.v24756, maskMove19), (EN.Certificate.SharedKeys.v25783, maskMove20), (EN.Certificate.SharedKeys.v22709, maskMove21), (EN.Certificate.SharedKeys.v22809, maskMove22), (EN.Certificate.SharedKeys.v26597, maskMove23), (EN.Certificate.SharedKeys.v26663, maskMove24), (EN.Certificate.SharedKeys.v27474, maskMove25), (EN.Certificate.SharedKeys.v27744, maskMove26), (EN.Certificate.SharedKeys.v27788, maskMove27), (EN.Certificate.SharedKeys.v27913, maskMove28), (EN.Certificate.SharedKeys.v27847, maskMove29), (EN.Certificate.SharedKeys.v27913, maskMove30), (EN.Certificate.SharedKeys.v28010, maskMove31), (EN.Certificate.SharedKeys.v28061, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-328857) 33554432, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04992, maskMove0), (EN.Certificate.SharedKeys.v16859, maskMove33), (EN.Certificate.SharedKeys.v17056, maskMove3), (EN.Certificate.SharedKeys.v18019, maskMove34), (EN.Certificate.SharedKeys.v18467, maskMove4), (EN.Certificate.SharedKeys.v21801, maskMove35), (EN.Certificate.SharedKeys.v21927, maskMove7), (EN.Certificate.SharedKeys.v21927, maskMove36), (EN.Certificate.SharedKeys.v22547, maskMove8), (EN.Certificate.SharedKeys.v19017, maskMove37), (EN.Certificate.SharedKeys.v19198, maskMove11), (EN.Certificate.SharedKeys.v22709, maskMove38), (EN.Certificate.SharedKeys.v22809, maskMove12), (EN.Certificate.SharedKeys.v26061, maskMove39), (EN.Certificate.SharedKeys.v26116, maskMove15), (EN.Certificate.SharedKeys.v26597, maskMove40), (EN.Certificate.SharedKeys.v26663, maskMove16), (EN.Certificate.SharedKeys.v24627, maskMove41), (EN.Certificate.SharedKeys.v24756, maskMove19), (EN.Certificate.SharedKeys.v25641, maskMove42), (EN.Certificate.SharedKeys.v25783, maskMove20), (EN.Certificate.SharedKeys.v26061, maskMove43), (EN.Certificate.SharedKeys.v26597, maskMove23), (EN.Certificate.SharedKeys.v26116, maskMove44), (EN.Certificate.SharedKeys.v26663, maskMove24), (EN.Certificate.SharedKeys.v27757, maskMove45), (EN.Certificate.SharedKeys.v27788, maskMove27), (EN.Certificate.SharedKeys.v27847, maskMove46), (EN.Certificate.SharedKeys.v27913, maskMove28), (EN.Certificate.SharedKeys.v27952, maskMove47), (EN.Certificate.SharedKeys.v28010, maskMove31), (EN.Certificate.SharedKeys.v28010, maskMove48), (EN.Certificate.SharedKeys.v28061, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-328857) 33554432, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04992, maskMove0), (EN.Certificate.SharedKeys.v16859, maskMove33), (EN.Certificate.SharedKeys.v17056, maskMove3), (EN.Certificate.SharedKeys.v18019, maskMove34), (EN.Certificate.SharedKeys.v18467, maskMove4), (EN.Certificate.SharedKeys.v21801, maskMove35), (EN.Certificate.SharedKeys.v21927, maskMove7), (EN.Certificate.SharedKeys.v21927, maskMove36), (EN.Certificate.SharedKeys.v22547, maskMove8), (EN.Certificate.SharedKeys.v19017, maskMove37), (EN.Certificate.SharedKeys.v19198, maskMove11), (EN.Certificate.SharedKeys.v22709, maskMove38), (EN.Certificate.SharedKeys.v22809, maskMove12), (EN.Certificate.SharedKeys.v26061, maskMove39), (EN.Certificate.SharedKeys.v26116, maskMove15), (EN.Certificate.SharedKeys.v26597, maskMove40), (EN.Certificate.SharedKeys.v26663, maskMove16), (EN.Certificate.SharedKeys.v24627, maskMove41), (EN.Certificate.SharedKeys.v24756, maskMove19), (EN.Certificate.SharedKeys.v25641, maskMove42), (EN.Certificate.SharedKeys.v25783, maskMove20), (EN.Certificate.SharedKeys.v26061, maskMove43), (EN.Certificate.SharedKeys.v26597, maskMove23), (EN.Certificate.SharedKeys.v26116, maskMove44), (EN.Certificate.SharedKeys.v26663, maskMove24), (EN.Certificate.SharedKeys.v27757, maskMove45), (EN.Certificate.SharedKeys.v27788, maskMove27), (EN.Certificate.SharedKeys.v27847, maskMove46), (EN.Certificate.SharedKeys.v27913, maskMove28), (EN.Certificate.SharedKeys.v27952, maskMove47), (EN.Certificate.SharedKeys.v28010, maskMove31), (EN.Certificate.SharedKeys.v28010, maskMove48), (EN.Certificate.SharedKeys.v28061, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1378003) 67108864, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04991, maskMove0), (EN.Certificate.SharedKeys.v18055, maskMove49), (EN.Certificate.SharedKeys.v18277, maskMove9), (EN.Certificate.SharedKeys.v22079, maskMove50), (EN.Certificate.SharedKeys.v22226, maskMove10), (EN.Certificate.SharedKeys.v19017, maskMove37), (EN.Certificate.SharedKeys.v19198, maskMove11), (EN.Certificate.SharedKeys.v22709, maskMove38), (EN.Certificate.SharedKeys.v22809, maskMove12), (EN.Certificate.SharedKeys.v24627, maskMove51), (EN.Certificate.SharedKeys.v25641, maskMove13), (EN.Certificate.SharedKeys.v24756, maskMove52), (EN.Certificate.SharedKeys.v25783, maskMove14), (EN.Certificate.SharedKeys.v26061, maskMove39), (EN.Certificate.SharedKeys.v26116, maskMove15), (EN.Certificate.SharedKeys.v26597, maskMove40), (EN.Certificate.SharedKeys.v26663, maskMove16), (EN.Certificate.SharedKeys.v27444, maskMove53), (EN.Certificate.SharedKeys.v27474, maskMove25), (EN.Certificate.SharedKeys.v27474, maskMove54), (EN.Certificate.SharedKeys.v27744, maskMove26), (EN.Certificate.SharedKeys.v27757, maskMove45), (EN.Certificate.SharedKeys.v27788, maskMove27), (EN.Certificate.SharedKeys.v27847, maskMove46), (EN.Certificate.SharedKeys.v27913, maskMove28), (EN.Certificate.SharedKeys.v27757, maskMove55), (EN.Certificate.SharedKeys.v27847, maskMove29), (EN.Certificate.SharedKeys.v27788, maskMove56), (EN.Certificate.SharedKeys.v27913, maskMove30), (EN.Certificate.SharedKeys.v27952, maskMove47), (EN.Certificate.SharedKeys.v28010, maskMove31), (EN.Certificate.SharedKeys.v28010, maskMove48), (EN.Certificate.SharedKeys.v28061, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1378003) 67108864, #[(⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04991, maskMove0), (EN.Certificate.SharedKeys.v18055, maskMove49), (EN.Certificate.SharedKeys.v18277, maskMove9), (EN.Certificate.SharedKeys.v22079, maskMove50), (EN.Certificate.SharedKeys.v22226, maskMove10), (EN.Certificate.SharedKeys.v19017, maskMove37), (EN.Certificate.SharedKeys.v19198, maskMove11), (EN.Certificate.SharedKeys.v22709, maskMove38), (EN.Certificate.SharedKeys.v22809, maskMove12), (EN.Certificate.SharedKeys.v24627, maskMove51), (EN.Certificate.SharedKeys.v25641, maskMove13), (EN.Certificate.SharedKeys.v24756, maskMove52), (EN.Certificate.SharedKeys.v25783, maskMove14), (EN.Certificate.SharedKeys.v26061, maskMove39), (EN.Certificate.SharedKeys.v26116, maskMove15), (EN.Certificate.SharedKeys.v26597, maskMove40), (EN.Certificate.SharedKeys.v26663, maskMove16), (EN.Certificate.SharedKeys.v27444, maskMove53), (EN.Certificate.SharedKeys.v27474, maskMove25), (EN.Certificate.SharedKeys.v27474, maskMove54), (EN.Certificate.SharedKeys.v27744, maskMove26), (EN.Certificate.SharedKeys.v27757, maskMove45), (EN.Certificate.SharedKeys.v27788, maskMove27), (EN.Certificate.SharedKeys.v27847, maskMove46), (EN.Certificate.SharedKeys.v27913, maskMove28), (EN.Certificate.SharedKeys.v27757, maskMove55), (EN.Certificate.SharedKeys.v27847, maskMove29), (EN.Certificate.SharedKeys.v27788, maskMove56), (EN.Certificate.SharedKeys.v27913, maskMove30), (EN.Certificate.SharedKeys.v27952, maskMove47), (EN.Certificate.SharedKeys.v28010, maskMove31), (EN.Certificate.SharedKeys.v28010, maskMove48), (EN.Certificate.SharedKeys.v28061, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5106997) 67108864, #[(⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00510, maskMove57), (EN.Certificate.SharedKeys.v01306, maskMove58), (EN.Certificate.SharedKeys.v01723, maskMove59), (EN.Certificate.SharedKeys.v02582, maskMove60), (EN.Certificate.SharedKeys.v03142, maskMove61), (EN.Certificate.SharedKeys.v02584, maskMove62), (EN.Certificate.SharedKeys.v03144, maskMove63), (EN.Certificate.SharedKeys.v03160, maskMove64), (EN.Certificate.SharedKeys.v03624, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (8553) 16777216, #[(⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00504, maskMove57), (EN.Certificate.SharedKeys.v01348, maskMove66), (EN.Certificate.SharedKeys.v02584, maskMove62), (EN.Certificate.SharedKeys.v02713, maskMove67), (EN.Certificate.SharedKeys.v03144, maskMove63), (EN.Certificate.SharedKeys.v01735, maskMove68), (EN.Certificate.SharedKeys.v03160, maskMove64), (EN.Certificate.SharedKeys.v03242, maskMove69), (EN.Certificate.SharedKeys.v03624, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-915245) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00507, maskMove57), (EN.Certificate.SharedKeys.v01439, maskMove70), (EN.Certificate.SharedKeys.v01723, maskMove59), (EN.Certificate.SharedKeys.v02704, maskMove71), (EN.Certificate.SharedKeys.v03142, maskMove61), (EN.Certificate.SharedKeys.v02713, maskMove67), (EN.Certificate.SharedKeys.v03144, maskMove63), (EN.Certificate.SharedKeys.v03242, maskMove69), (EN.Certificate.SharedKeys.v03624, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2035851) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00505, maskMove57), (EN.Certificate.SharedKeys.v01343, maskMove72), (EN.Certificate.SharedKeys.v02582, maskMove60), (EN.Certificate.SharedKeys.v02704, maskMove71), (EN.Certificate.SharedKeys.v03142, maskMove61), (EN.Certificate.SharedKeys.v01735, maskMove68), (EN.Certificate.SharedKeys.v03160, maskMove64), (EN.Certificate.SharedKeys.v03242, maskMove69), (EN.Certificate.SharedKeys.v03624, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-72499) 8388608, #[(⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01339, maskMove58), (EN.Certificate.SharedKeys.v05000, maskMove73), (EN.Certificate.SharedKeys.v05523, maskMove74), (EN.Certificate.SharedKeys.v06232, maskMove75), (EN.Certificate.SharedKeys.v06686, maskMove76), (EN.Certificate.SharedKeys.v07419, maskMove77), (EN.Certificate.SharedKeys.v08376, maskMove78), (EN.Certificate.SharedKeys.v09114, maskMove79), (EN.Certificate.SharedKeys.v09261, maskMove80), (EN.Certificate.SharedKeys.v09753, maskMove81), (EN.Certificate.SharedKeys.v09893, maskMove82), (EN.Certificate.SharedKeys.v10296, maskMove83), (EN.Certificate.SharedKeys.v10519, maskMove84), (EN.Certificate.SharedKeys.v10945, maskMove85), (EN.Certificate.SharedKeys.v11036, maskMove86), (EN.Certificate.SharedKeys.v11219, maskMove87), (EN.Certificate.SharedKeys.v11444, maskMove88)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-33469) 16777216, #[(⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01348, maskMove58), (EN.Certificate.SharedKeys.v04089, maskMove89), (EN.Certificate.SharedKeys.v04339, maskMove90), (EN.Certificate.SharedKeys.v05523, maskMove74), (EN.Certificate.SharedKeys.v06686, maskMove76), (EN.Certificate.SharedKeys.v05577, maskMove91), (EN.Certificate.SharedKeys.v06731, maskMove92), (EN.Certificate.SharedKeys.v08376, maskMove78), (EN.Certificate.SharedKeys.v09261, maskMove80), (EN.Certificate.SharedKeys.v07259, maskMove93), (EN.Certificate.SharedKeys.v07803, maskMove94), (EN.Certificate.SharedKeys.v09893, maskMove82), (EN.Certificate.SharedKeys.v10519, maskMove84), (EN.Certificate.SharedKeys.v09941, maskMove95), (EN.Certificate.SharedKeys.v10574, maskMove96), (EN.Certificate.SharedKeys.v11036, maskMove86), (EN.Certificate.SharedKeys.v11444, maskMove88)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2339269) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01338, maskMove58), (EN.Certificate.SharedKeys.v05040, maskMove97), (EN.Certificate.SharedKeys.v05577, maskMove91), (EN.Certificate.SharedKeys.v06286, maskMove98), (EN.Certificate.SharedKeys.v06731, maskMove92), (EN.Certificate.SharedKeys.v07419, maskMove77), (EN.Certificate.SharedKeys.v08376, maskMove78), (EN.Certificate.SharedKeys.v09114, maskMove79), (EN.Certificate.SharedKeys.v09261, maskMove80), (EN.Certificate.SharedKeys.v09787, maskMove99), (EN.Certificate.SharedKeys.v09941, maskMove95), (EN.Certificate.SharedKeys.v10349, maskMove100), (EN.Certificate.SharedKeys.v10574, maskMove96), (EN.Certificate.SharedKeys.v10945, maskMove85), (EN.Certificate.SharedKeys.v11036, maskMove86), (EN.Certificate.SharedKeys.v11219, maskMove87), (EN.Certificate.SharedKeys.v11444, maskMove88)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1105643) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01343, maskMove58), (EN.Certificate.SharedKeys.v04232, maskMove101), (EN.Certificate.SharedKeys.v04339, maskMove90), (EN.Certificate.SharedKeys.v06232, maskMove75), (EN.Certificate.SharedKeys.v06686, maskMove76), (EN.Certificate.SharedKeys.v06286, maskMove98), (EN.Certificate.SharedKeys.v06731, maskMove92), (EN.Certificate.SharedKeys.v09114, maskMove79), (EN.Certificate.SharedKeys.v09261, maskMove80), (EN.Certificate.SharedKeys.v07609, maskMove102), (EN.Certificate.SharedKeys.v07803, maskMove94), (EN.Certificate.SharedKeys.v10296, maskMove83), (EN.Certificate.SharedKeys.v10519, maskMove84), (EN.Certificate.SharedKeys.v10349, maskMove100), (EN.Certificate.SharedKeys.v10574, maskMove96), (EN.Certificate.SharedKeys.v11219, maskMove87), (EN.Certificate.SharedKeys.v11444, maskMove88)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-269529) 8388608, #[(⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01337, maskMove58), (EN.Certificate.SharedKeys.v07052, maskMove103), (EN.Certificate.SharedKeys.v07259, maskMove93), (EN.Certificate.SharedKeys.v07609, maskMove102), (EN.Certificate.SharedKeys.v07803, maskMove94), (EN.Certificate.SharedKeys.v09753, maskMove81), (EN.Certificate.SharedKeys.v09893, maskMove82), (EN.Certificate.SharedKeys.v10296, maskMove83), (EN.Certificate.SharedKeys.v10519, maskMove84), (EN.Certificate.SharedKeys.v09787, maskMove99), (EN.Certificate.SharedKeys.v09941, maskMove95), (EN.Certificate.SharedKeys.v10349, maskMove100), (EN.Certificate.SharedKeys.v10574, maskMove96), (EN.Certificate.SharedKeys.v10945, maskMove85), (EN.Certificate.SharedKeys.v11036, maskMove86), (EN.Certificate.SharedKeys.v11219, maskMove87), (EN.Certificate.SharedKeys.v11444, maskMove88)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2743155) 67108864, #[(⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01306, maskMove58), (EN.Certificate.SharedKeys.v04076, maskMove89), (EN.Certificate.SharedKeys.v04327, maskMove90), (EN.Certificate.SharedKeys.v05500, maskMove74), (EN.Certificate.SharedKeys.v06670, maskMove76), (EN.Certificate.SharedKeys.v05502, maskMove91), (EN.Certificate.SharedKeys.v06672, maskMove92), (EN.Certificate.SharedKeys.v08348, maskMove78), (EN.Certificate.SharedKeys.v09226, maskMove80), (EN.Certificate.SharedKeys.v07253, maskMove93), (EN.Certificate.SharedKeys.v07789, maskMove94), (EN.Certificate.SharedKeys.v09864, maskMove82), (EN.Certificate.SharedKeys.v10483, maskMove84), (EN.Certificate.SharedKeys.v09865, maskMove95), (EN.Certificate.SharedKeys.v10484, maskMove96), (EN.Certificate.SharedKeys.v11004, maskMove86), (EN.Certificate.SharedKeys.v11430, maskMove88)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-702349) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01298, maskMove58), (EN.Certificate.SharedKeys.v04999, maskMove97), (EN.Certificate.SharedKeys.v05502, maskMove91), (EN.Certificate.SharedKeys.v06218, maskMove98), (EN.Certificate.SharedKeys.v06672, maskMove92), (EN.Certificate.SharedKeys.v07424, maskMove77), (EN.Certificate.SharedKeys.v08348, maskMove78), (EN.Certificate.SharedKeys.v09096, maskMove79), (EN.Certificate.SharedKeys.v09226, maskMove80), (EN.Certificate.SharedKeys.v09750, maskMove99), (EN.Certificate.SharedKeys.v09865, maskMove95), (EN.Certificate.SharedKeys.v10284, maskMove100), (EN.Certificate.SharedKeys.v10484, maskMove96), (EN.Certificate.SharedKeys.v10935, maskMove104), (EN.Certificate.SharedKeys.v11004, maskMove86), (EN.Certificate.SharedKeys.v11205, maskMove87), (EN.Certificate.SharedKeys.v11430, maskMove88)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-173191) 4194304, #[(⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01302, maskMove0), (EN.Certificate.SharedKeys.v04219, maskMove1), (EN.Certificate.SharedKeys.v04327, maskMove2), (EN.Certificate.SharedKeys.v06216, maskMove3), (EN.Certificate.SharedKeys.v06670, maskMove4), (EN.Certificate.SharedKeys.v06218, maskMove5), (EN.Certificate.SharedKeys.v06672, maskMove6), (EN.Certificate.SharedKeys.v09096, maskMove7), (EN.Certificate.SharedKeys.v09226, maskMove8), (EN.Certificate.SharedKeys.v07602, maskMove9), (EN.Certificate.SharedKeys.v07789, maskMove10), (EN.Certificate.SharedKeys.v10283, maskMove11), (EN.Certificate.SharedKeys.v10483, maskMove12), (EN.Certificate.SharedKeys.v10284, maskMove13), (EN.Certificate.SharedKeys.v10484, maskMove14), (EN.Certificate.SharedKeys.v11205, maskMove15), (EN.Certificate.SharedKeys.v11430, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1963793) 33554432, #[(⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01299, maskMove0), (EN.Certificate.SharedKeys.v04997, maskMove17), (EN.Certificate.SharedKeys.v05500, maskMove18), (EN.Certificate.SharedKeys.v06216, maskMove3), (EN.Certificate.SharedKeys.v06670, maskMove4), (EN.Certificate.SharedKeys.v07424, maskMove19), (EN.Certificate.SharedKeys.v08348, maskMove20), (EN.Certificate.SharedKeys.v09096, maskMove7), (EN.Certificate.SharedKeys.v09226, maskMove8), (EN.Certificate.SharedKeys.v09749, maskMove21), (EN.Certificate.SharedKeys.v09864, maskMove22), (EN.Certificate.SharedKeys.v10283, maskMove11), (EN.Certificate.SharedKeys.v10483, maskMove12), (EN.Certificate.SharedKeys.v10935, maskMove23), (EN.Certificate.SharedKeys.v11004, maskMove24), (EN.Certificate.SharedKeys.v11205, maskMove15), (EN.Certificate.SharedKeys.v11430, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2198147) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01297, maskMove0), (EN.Certificate.SharedKeys.v07045, maskMove25), (EN.Certificate.SharedKeys.v07253, maskMove26), (EN.Certificate.SharedKeys.v07602, maskMove9), (EN.Certificate.SharedKeys.v07789, maskMove10), (EN.Certificate.SharedKeys.v09749, maskMove21), (EN.Certificate.SharedKeys.v09864, maskMove22), (EN.Certificate.SharedKeys.v10283, maskMove11), (EN.Certificate.SharedKeys.v10483, maskMove12), (EN.Certificate.SharedKeys.v09750, maskMove27), (EN.Certificate.SharedKeys.v09865, maskMove28), (EN.Certificate.SharedKeys.v10284, maskMove13), (EN.Certificate.SharedKeys.v10484, maskMove14), (EN.Certificate.SharedKeys.v10935, maskMove23), (EN.Certificate.SharedKeys.v11004, maskMove24), (EN.Certificate.SharedKeys.v11205, maskMove15), (EN.Certificate.SharedKeys.v11430, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4396135) 67108864, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05000, maskMove29), (EN.Certificate.SharedKeys.v16261, maskMove30), (EN.Certificate.SharedKeys.v16913, maskMove31), (EN.Certificate.SharedKeys.v17057, maskMove32), (EN.Certificate.SharedKeys.v18469, maskMove33), (EN.Certificate.SharedKeys.v18020, maskMove34), (EN.Certificate.SharedKeys.v18471, maskMove35), (EN.Certificate.SharedKeys.v21928, maskMove36), (EN.Certificate.SharedKeys.v22549, maskMove37), (EN.Certificate.SharedKeys.v18278, maskMove38), (EN.Certificate.SharedKeys.v22228, maskMove39), (EN.Certificate.SharedKeys.v19200, maskMove40), (EN.Certificate.SharedKeys.v22811, maskMove41), (EN.Certificate.SharedKeys.v25642, maskMove42), (EN.Certificate.SharedKeys.v25785, maskMove43), (EN.Certificate.SharedKeys.v26117, maskMove44), (EN.Certificate.SharedKeys.v26664, maskMove45), (EN.Certificate.SharedKeys.v22082, maskMove46), (EN.Certificate.SharedKeys.v22230, maskMove47), (EN.Certificate.SharedKeys.v24759, maskMove48), (EN.Certificate.SharedKeys.v25788, maskMove49), (EN.Certificate.SharedKeys.v22712, maskMove50), (EN.Certificate.SharedKeys.v22813, maskMove51), (EN.Certificate.SharedKeys.v26604, maskMove52), (EN.Certificate.SharedKeys.v26670, maskMove53), (EN.Certificate.SharedKeys.v27475, maskMove54), (EN.Certificate.SharedKeys.v27745, maskMove55), (EN.Certificate.SharedKeys.v27789, maskMove56), (EN.Certificate.SharedKeys.v27914, maskMove57), (EN.Certificate.SharedKeys.v27850, maskMove58), (EN.Certificate.SharedKeys.v27916, maskMove59), (EN.Certificate.SharedKeys.v28011, maskMove60), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3553257) 33554432, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04999, maskMove29), (EN.Certificate.SharedKeys.v16263, maskMove62), (EN.Certificate.SharedKeys.v16913, maskMove31), (EN.Certificate.SharedKeys.v18023, maskMove63), (EN.Certificate.SharedKeys.v18469, maskMove33), (EN.Certificate.SharedKeys.v17059, maskMove64), (EN.Certificate.SharedKeys.v18471, maskMove35), (EN.Certificate.SharedKeys.v21930, maskMove65), (EN.Certificate.SharedKeys.v22549, maskMove37), (EN.Certificate.SharedKeys.v22080, maskMove66), (EN.Certificate.SharedKeys.v22228, maskMove39), (EN.Certificate.SharedKeys.v22710, maskMove67), (EN.Certificate.SharedKeys.v22811, maskMove41), (EN.Certificate.SharedKeys.v24760, maskMove68), (EN.Certificate.SharedKeys.v25785, maskMove43), (EN.Certificate.SharedKeys.v26598, maskMove69), (EN.Certificate.SharedKeys.v26664, maskMove45), (EN.Certificate.SharedKeys.v18280, maskMove70), (EN.Certificate.SharedKeys.v22230, maskMove47), (EN.Certificate.SharedKeys.v25644, maskMove71), (EN.Certificate.SharedKeys.v25788, maskMove49), (EN.Certificate.SharedKeys.v19202, maskMove72), (EN.Certificate.SharedKeys.v22813, maskMove51), (EN.Certificate.SharedKeys.v26122, maskMove73), (EN.Certificate.SharedKeys.v26670, maskMove53), (EN.Certificate.SharedKeys.v27479, maskMove74), (EN.Certificate.SharedKeys.v27745, maskMove55), (EN.Certificate.SharedKeys.v27848, maskMove75), (EN.Certificate.SharedKeys.v27914, maskMove57), (EN.Certificate.SharedKeys.v27794, maskMove76), (EN.Certificate.SharedKeys.v27916, maskMove59), (EN.Certificate.SharedKeys.v28013, maskMove77), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-9761961) 67108864, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04998, maskMove29), (EN.Certificate.SharedKeys.v16860, maskMove78), (EN.Certificate.SharedKeys.v17057, maskMove32), (EN.Certificate.SharedKeys.v18023, maskMove63), (EN.Certificate.SharedKeys.v18469, maskMove33), (EN.Certificate.SharedKeys.v21802, maskMove79), (EN.Certificate.SharedKeys.v21928, maskMove36), (EN.Certificate.SharedKeys.v21930, maskMove65), (EN.Certificate.SharedKeys.v22549, maskMove37), (EN.Certificate.SharedKeys.v19018, maskMove80), (EN.Certificate.SharedKeys.v19200, maskMove40), (EN.Certificate.SharedKeys.v22710, maskMove67), (EN.Certificate.SharedKeys.v22811, maskMove41), (EN.Certificate.SharedKeys.v26062, maskMove81), (EN.Certificate.SharedKeys.v26117, maskMove44), (EN.Certificate.SharedKeys.v26598, maskMove69), (EN.Certificate.SharedKeys.v26664, maskMove45), (EN.Certificate.SharedKeys.v24629, maskMove82), (EN.Certificate.SharedKeys.v24759, maskMove48), (EN.Certificate.SharedKeys.v25644, maskMove71), (EN.Certificate.SharedKeys.v25788, maskMove49), (EN.Certificate.SharedKeys.v26067, maskMove83), (EN.Certificate.SharedKeys.v26604, maskMove52), (EN.Certificate.SharedKeys.v26122, maskMove73), (EN.Certificate.SharedKeys.v26670, maskMove53), (EN.Certificate.SharedKeys.v27758, maskMove84), (EN.Certificate.SharedKeys.v27789, maskMove56), (EN.Certificate.SharedKeys.v27848, maskMove75), (EN.Certificate.SharedKeys.v27914, maskMove57), (EN.Certificate.SharedKeys.v27953, maskMove85), (EN.Certificate.SharedKeys.v28011, maskMove60), (EN.Certificate.SharedKeys.v28013, maskMove77), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-9744421) 67108864, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04997, maskMove29), (EN.Certificate.SharedKeys.v16862, maskMove86), (EN.Certificate.SharedKeys.v18020, maskMove34), (EN.Certificate.SharedKeys.v17059, maskMove64), (EN.Certificate.SharedKeys.v18471, maskMove35), (EN.Certificate.SharedKeys.v21802, maskMove79), (EN.Certificate.SharedKeys.v21928, maskMove36), (EN.Certificate.SharedKeys.v21930, maskMove65), (EN.Certificate.SharedKeys.v22549, maskMove37), (EN.Certificate.SharedKeys.v24630, maskMove87), (EN.Certificate.SharedKeys.v25642, maskMove42), (EN.Certificate.SharedKeys.v24760, maskMove68), (EN.Certificate.SharedKeys.v25785, maskMove43), (EN.Certificate.SharedKeys.v26062, maskMove81), (EN.Certificate.SharedKeys.v26117, maskMove44), (EN.Certificate.SharedKeys.v26598, maskMove69), (EN.Certificate.SharedKeys.v26664, maskMove45), (EN.Certificate.SharedKeys.v19020, maskMove88), (EN.Certificate.SharedKeys.v22712, maskMove50), (EN.Certificate.SharedKeys.v19202, maskMove72), (EN.Certificate.SharedKeys.v22813, maskMove51), (EN.Certificate.SharedKeys.v26067, maskMove83), (EN.Certificate.SharedKeys.v26604, maskMove52), (EN.Certificate.SharedKeys.v26122, maskMove73), (EN.Certificate.SharedKeys.v26670, maskMove53), (EN.Certificate.SharedKeys.v27763, maskMove89), (EN.Certificate.SharedKeys.v27850, maskMove58), (EN.Certificate.SharedKeys.v27794, maskMove76), (EN.Certificate.SharedKeys.v27916, maskMove59), (EN.Certificate.SharedKeys.v27953, maskMove85), (EN.Certificate.SharedKeys.v28011, maskMove60), (EN.Certificate.SharedKeys.v28013, maskMove77), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (322939) 16777216, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04996, maskMove29), (EN.Certificate.SharedKeys.v18056, maskMove90), (EN.Certificate.SharedKeys.v18278, maskMove38), (EN.Certificate.SharedKeys.v22080, maskMove66), (EN.Certificate.SharedKeys.v22228, maskMove39), (EN.Certificate.SharedKeys.v19018, maskMove80), (EN.Certificate.SharedKeys.v19200, maskMove40), (EN.Certificate.SharedKeys.v22710, maskMove67), (EN.Certificate.SharedKeys.v22811, maskMove41), (EN.Certificate.SharedKeys.v24630, maskMove87), (EN.Certificate.SharedKeys.v25642, maskMove42), (EN.Certificate.SharedKeys.v24760, maskMove68), (EN.Certificate.SharedKeys.v25785, maskMove43), (EN.Certificate.SharedKeys.v26062, maskMove81), (EN.Certificate.SharedKeys.v26117, maskMove44), (EN.Certificate.SharedKeys.v26598, maskMove69), (EN.Certificate.SharedKeys.v26664, maskMove45), (EN.Certificate.SharedKeys.v27445, maskMove91), (EN.Certificate.SharedKeys.v27475, maskMove54), (EN.Certificate.SharedKeys.v27479, maskMove74), (EN.Certificate.SharedKeys.v27745, maskMove55), (EN.Certificate.SharedKeys.v27758, maskMove84), (EN.Certificate.SharedKeys.v27789, maskMove56), (EN.Certificate.SharedKeys.v27848, maskMove75), (EN.Certificate.SharedKeys.v27914, maskMove57), (EN.Certificate.SharedKeys.v27763, maskMove89), (EN.Certificate.SharedKeys.v27850, maskMove58), (EN.Certificate.SharedKeys.v27794, maskMove76), (EN.Certificate.SharedKeys.v27916, maskMove59), (EN.Certificate.SharedKeys.v27953, maskMove85), (EN.Certificate.SharedKeys.v28011, maskMove60), (EN.Certificate.SharedKeys.v28013, maskMove77), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1212267) 67108864, #[(⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04995, maskMove29), (EN.Certificate.SharedKeys.v18060, maskMove92), (EN.Certificate.SharedKeys.v22082, maskMove46), (EN.Certificate.SharedKeys.v18280, maskMove70), (EN.Certificate.SharedKeys.v22230, maskMove47), (EN.Certificate.SharedKeys.v24629, maskMove82), (EN.Certificate.SharedKeys.v24759, maskMove48), (EN.Certificate.SharedKeys.v25644, maskMove71), (EN.Certificate.SharedKeys.v25788, maskMove49), (EN.Certificate.SharedKeys.v19020, maskMove88), (EN.Certificate.SharedKeys.v22712, maskMove50), (EN.Certificate.SharedKeys.v19202, maskMove72), (EN.Certificate.SharedKeys.v22813, maskMove51), (EN.Certificate.SharedKeys.v26067, maskMove83), (EN.Certificate.SharedKeys.v26604, maskMove52), (EN.Certificate.SharedKeys.v26122, maskMove73), (EN.Certificate.SharedKeys.v26670, maskMove53), (EN.Certificate.SharedKeys.v27445, maskMove91), (EN.Certificate.SharedKeys.v27475, maskMove54), (EN.Certificate.SharedKeys.v27479, maskMove74), (EN.Certificate.SharedKeys.v27745, maskMove55), (EN.Certificate.SharedKeys.v27758, maskMove84), (EN.Certificate.SharedKeys.v27789, maskMove56), (EN.Certificate.SharedKeys.v27848, maskMove75), (EN.Certificate.SharedKeys.v27914, maskMove57), (EN.Certificate.SharedKeys.v27763, maskMove89), (EN.Certificate.SharedKeys.v27850, maskMove58), (EN.Certificate.SharedKeys.v27794, maskMove76), (EN.Certificate.SharedKeys.v27916, maskMove59), (EN.Certificate.SharedKeys.v27953, maskMove85), (EN.Certificate.SharedKeys.v28011, maskMove60), (EN.Certificate.SharedKeys.v28013, maskMove77), (EN.Certificate.SharedKeys.v28062, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (31903) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01327, maskMove0), (EN.Certificate.SharedKeys.v04083, maskMove93), (EN.Certificate.SharedKeys.v04333, maskMove2), (EN.Certificate.SharedKeys.v05516, maskMove18), (EN.Certificate.SharedKeys.v06679, maskMove4), (EN.Certificate.SharedKeys.v05556, maskMove94), (EN.Certificate.SharedKeys.v06718, maskMove6), (EN.Certificate.SharedKeys.v08362, maskMove20), (EN.Certificate.SharedKeys.v09233, maskMove8), (EN.Certificate.SharedKeys.v07228, maskMove26), (EN.Certificate.SharedKeys.v07757, maskMove10), (EN.Certificate.SharedKeys.v09872, maskMove22), (EN.Certificate.SharedKeys.v10491, maskMove12), (EN.Certificate.SharedKeys.v09913, maskMove28), (EN.Certificate.SharedKeys.v10539, maskMove14), (EN.Certificate.SharedKeys.v11011, maskMove24), (EN.Certificate.SharedKeys.v11437, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1234905) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01318, maskMove0), (EN.Certificate.SharedKeys.v05006, maskMove17), (EN.Certificate.SharedKeys.v05516, maskMove18), (EN.Certificate.SharedKeys.v06225, maskMove3), (EN.Certificate.SharedKeys.v06679, maskMove4), (EN.Certificate.SharedKeys.v07437, maskMove19), (EN.Certificate.SharedKeys.v08362, maskMove20), (EN.Certificate.SharedKeys.v09102, maskMove7), (EN.Certificate.SharedKeys.v09233, maskMove8), (EN.Certificate.SharedKeys.v09750, maskMove95), (EN.Certificate.SharedKeys.v09872, maskMove22), (EN.Certificate.SharedKeys.v10284, maskMove96), (EN.Certificate.SharedKeys.v10491, maskMove12), (EN.Certificate.SharedKeys.v10942, maskMove23), (EN.Certificate.SharedKeys.v11011, maskMove24), (EN.Certificate.SharedKeys.v11212, maskMove15), (EN.Certificate.SharedKeys.v11437, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2937743) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01322, maskMove0), (EN.Certificate.SharedKeys.v04226, maskMove1), (EN.Certificate.SharedKeys.v04333, maskMove2), (EN.Certificate.SharedKeys.v06225, maskMove3), (EN.Certificate.SharedKeys.v06679, maskMove4), (EN.Certificate.SharedKeys.v06265, maskMove5), (EN.Certificate.SharedKeys.v06718, maskMove6), (EN.Certificate.SharedKeys.v09102, maskMove7), (EN.Certificate.SharedKeys.v09233, maskMove8), (EN.Certificate.SharedKeys.v07572, maskMove9), (EN.Certificate.SharedKeys.v07757, maskMove10), (EN.Certificate.SharedKeys.v10284, maskMove96), (EN.Certificate.SharedKeys.v10491, maskMove12), (EN.Certificate.SharedKeys.v10315, maskMove97), (EN.Certificate.SharedKeys.v10539, maskMove14), (EN.Certificate.SharedKeys.v11212, maskMove15), (EN.Certificate.SharedKeys.v11437, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (4875339) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01317, maskMove0), (EN.Certificate.SharedKeys.v05022, maskMove98), (EN.Certificate.SharedKeys.v05556, maskMove94), (EN.Certificate.SharedKeys.v06265, maskMove5), (EN.Certificate.SharedKeys.v06718, maskMove6), (EN.Certificate.SharedKeys.v07437, maskMove19), (EN.Certificate.SharedKeys.v08362, maskMove20), (EN.Certificate.SharedKeys.v09102, maskMove7), (EN.Certificate.SharedKeys.v09233, maskMove8), (EN.Certificate.SharedKeys.v09766, maskMove99), (EN.Certificate.SharedKeys.v09913, maskMove28), (EN.Certificate.SharedKeys.v10315, maskMove97), (EN.Certificate.SharedKeys.v10539, maskMove14), (EN.Certificate.SharedKeys.v10942, maskMove23), (EN.Certificate.SharedKeys.v11011, maskMove24), (EN.Certificate.SharedKeys.v11212, maskMove15), (EN.Certificate.SharedKeys.v11437, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1977107) 16777216, #[(⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01316, maskMove0), (EN.Certificate.SharedKeys.v07019, maskMove25), (EN.Certificate.SharedKeys.v07228, maskMove26), (EN.Certificate.SharedKeys.v07572, maskMove9), (EN.Certificate.SharedKeys.v07757, maskMove10), (EN.Certificate.SharedKeys.v09750, maskMove95), (EN.Certificate.SharedKeys.v09872, maskMove22), (EN.Certificate.SharedKeys.v10284, maskMove96), (EN.Certificate.SharedKeys.v10491, maskMove12), (EN.Certificate.SharedKeys.v09766, maskMove99), (EN.Certificate.SharedKeys.v09913, maskMove28), (EN.Certificate.SharedKeys.v10315, maskMove97), (EN.Certificate.SharedKeys.v10539, maskMove14), (EN.Certificate.SharedKeys.v10942, maskMove23), (EN.Certificate.SharedKeys.v11011, maskMove24), (EN.Certificate.SharedKeys.v11212, maskMove15), (EN.Certificate.SharedKeys.v11437, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-258707) 8388608, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05007, maskMove29), (EN.Certificate.SharedKeys.v16262, maskMove30), (EN.Certificate.SharedKeys.v16915, maskMove31), (EN.Certificate.SharedKeys.v17058, maskMove32), (EN.Certificate.SharedKeys.v18470, maskMove33), (EN.Certificate.SharedKeys.v18022, maskMove34), (EN.Certificate.SharedKeys.v18473, maskMove35), (EN.Certificate.SharedKeys.v21929, maskMove36), (EN.Certificate.SharedKeys.v22550, maskMove37), (EN.Certificate.SharedKeys.v18279, maskMove100), (EN.Certificate.SharedKeys.v22229, maskMove39), (EN.Certificate.SharedKeys.v19201, maskMove40), (EN.Certificate.SharedKeys.v22812, maskMove41), (EN.Certificate.SharedKeys.v25643, maskMove42), (EN.Certificate.SharedKeys.v25786, maskMove43), (EN.Certificate.SharedKeys.v26118, maskMove44), (EN.Certificate.SharedKeys.v26665, maskMove45), (EN.Certificate.SharedKeys.v22084, maskMove46), (EN.Certificate.SharedKeys.v22233, maskMove47), (EN.Certificate.SharedKeys.v24758, maskMove48), (EN.Certificate.SharedKeys.v25789, maskMove49), (EN.Certificate.SharedKeys.v22716, maskMove50), (EN.Certificate.SharedKeys.v22817, maskMove51), (EN.Certificate.SharedKeys.v26605, maskMove52), (EN.Certificate.SharedKeys.v26671, maskMove53), (EN.Certificate.SharedKeys.v27476, maskMove54), (EN.Certificate.SharedKeys.v27746, maskMove55), (EN.Certificate.SharedKeys.v27790, maskMove56), (EN.Certificate.SharedKeys.v27915, maskMove57), (EN.Certificate.SharedKeys.v27851, maskMove58), (EN.Certificate.SharedKeys.v27917, maskMove59), (EN.Certificate.SharedKeys.v28012, maskMove60), (EN.Certificate.SharedKeys.v28063, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1021447) 33554432, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05006, maskMove29), (EN.Certificate.SharedKeys.v16264, maskMove62), (EN.Certificate.SharedKeys.v16915, maskMove31), (EN.Certificate.SharedKeys.v18024, maskMove63), (EN.Certificate.SharedKeys.v18470, maskMove33), (EN.Certificate.SharedKeys.v17061, maskMove64), (EN.Certificate.SharedKeys.v18473, maskMove35), (EN.Certificate.SharedKeys.v21931, maskMove65), (EN.Certificate.SharedKeys.v22550, maskMove37), (EN.Certificate.SharedKeys.v22081, maskMove66), (EN.Certificate.SharedKeys.v22229, maskMove39), (EN.Certificate.SharedKeys.v22711, maskMove67), (EN.Certificate.SharedKeys.v22812, maskMove41), (EN.Certificate.SharedKeys.v24763, maskMove68), (EN.Certificate.SharedKeys.v25786, maskMove43), (EN.Certificate.SharedKeys.v26599, maskMove69), (EN.Certificate.SharedKeys.v26665, maskMove45), (EN.Certificate.SharedKeys.v18280, maskMove101), (EN.Certificate.SharedKeys.v22233, maskMove47), (EN.Certificate.SharedKeys.v25644, maskMove102), (EN.Certificate.SharedKeys.v25789, maskMove49), (EN.Certificate.SharedKeys.v19205, maskMove72), (EN.Certificate.SharedKeys.v22817, maskMove51), (EN.Certificate.SharedKeys.v26124, maskMove73), (EN.Certificate.SharedKeys.v26671, maskMove53), (EN.Certificate.SharedKeys.v27481, maskMove74), (EN.Certificate.SharedKeys.v27746, maskMove55), (EN.Certificate.SharedKeys.v27849, maskMove75), (EN.Certificate.SharedKeys.v27915, maskMove57), (EN.Certificate.SharedKeys.v27796, maskMove76), (EN.Certificate.SharedKeys.v27917, maskMove59), (EN.Certificate.SharedKeys.v28014, maskMove77), (EN.Certificate.SharedKeys.v28063, maskMove61)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-7744161) 67108864, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05005, maskMove0), (EN.Certificate.SharedKeys.v16861, maskMove1), (EN.Certificate.SharedKeys.v17058, maskMove2), (EN.Certificate.SharedKeys.v18024, maskMove3), (EN.Certificate.SharedKeys.v18470, maskMove4), (EN.Certificate.SharedKeys.v21803, maskMove5), (EN.Certificate.SharedKeys.v21929, maskMove6), (EN.Certificate.SharedKeys.v21931, maskMove7), (EN.Certificate.SharedKeys.v22550, maskMove8), (EN.Certificate.SharedKeys.v19019, maskMove9), (EN.Certificate.SharedKeys.v19201, maskMove10), (EN.Certificate.SharedKeys.v22711, maskMove11), (EN.Certificate.SharedKeys.v22812, maskMove12), (EN.Certificate.SharedKeys.v26063, maskMove13), (EN.Certificate.SharedKeys.v26118, maskMove14), (EN.Certificate.SharedKeys.v26599, maskMove15), (EN.Certificate.SharedKeys.v26665, maskMove16), (EN.Certificate.SharedKeys.v24628, maskMove17), (EN.Certificate.SharedKeys.v24758, maskMove18), (EN.Certificate.SharedKeys.v25644, maskMove19), (EN.Certificate.SharedKeys.v25789, maskMove20), (EN.Certificate.SharedKeys.v26069, maskMove21), (EN.Certificate.SharedKeys.v26605, maskMove22), (EN.Certificate.SharedKeys.v26124, maskMove23), (EN.Certificate.SharedKeys.v26671, maskMove24), (EN.Certificate.SharedKeys.v27759, maskMove25), (EN.Certificate.SharedKeys.v27790, maskMove26), (EN.Certificate.SharedKeys.v27849, maskMove27), (EN.Certificate.SharedKeys.v27915, maskMove28), (EN.Certificate.SharedKeys.v27954, maskMove29), (EN.Certificate.SharedKeys.v28012, maskMove30), (EN.Certificate.SharedKeys.v28014, maskMove31), (EN.Certificate.SharedKeys.v28063, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-70889) 4194304, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05004, maskMove0), (EN.Certificate.SharedKeys.v16865, maskMove33), (EN.Certificate.SharedKeys.v18022, maskMove34), (EN.Certificate.SharedKeys.v17061, maskMove35), (EN.Certificate.SharedKeys.v18473, maskMove36), (EN.Certificate.SharedKeys.v21803, maskMove5), (EN.Certificate.SharedKeys.v21929, maskMove6), (EN.Certificate.SharedKeys.v21931, maskMove7), (EN.Certificate.SharedKeys.v22550, maskMove8), (EN.Certificate.SharedKeys.v24633, maskMove37), (EN.Certificate.SharedKeys.v25643, maskMove38), (EN.Certificate.SharedKeys.v24763, maskMove39), (EN.Certificate.SharedKeys.v25786, maskMove40), (EN.Certificate.SharedKeys.v26063, maskMove13), (EN.Certificate.SharedKeys.v26118, maskMove14), (EN.Certificate.SharedKeys.v26599, maskMove15), (EN.Certificate.SharedKeys.v26665, maskMove16), (EN.Certificate.SharedKeys.v19023, maskMove41), (EN.Certificate.SharedKeys.v22716, maskMove42), (EN.Certificate.SharedKeys.v19205, maskMove43), (EN.Certificate.SharedKeys.v22817, maskMove44), (EN.Certificate.SharedKeys.v26069, maskMove21), (EN.Certificate.SharedKeys.v26605, maskMove22), (EN.Certificate.SharedKeys.v26124, maskMove23), (EN.Certificate.SharedKeys.v26671, maskMove24), (EN.Certificate.SharedKeys.v27765, maskMove45), (EN.Certificate.SharedKeys.v27851, maskMove46), (EN.Certificate.SharedKeys.v27796, maskMove47), (EN.Certificate.SharedKeys.v27917, maskMove48), (EN.Certificate.SharedKeys.v27954, maskMove29), (EN.Certificate.SharedKeys.v28012, maskMove30), (EN.Certificate.SharedKeys.v28014, maskMove31), (EN.Certificate.SharedKeys.v28063, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-758353) 67108864, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05003, maskMove0), (EN.Certificate.SharedKeys.v18057, maskMove49), (EN.Certificate.SharedKeys.v18279, maskMove50), (EN.Certificate.SharedKeys.v22081, maskMove51), (EN.Certificate.SharedKeys.v22229, maskMove52), (EN.Certificate.SharedKeys.v19019, maskMove9), (EN.Certificate.SharedKeys.v19201, maskMove10), (EN.Certificate.SharedKeys.v22711, maskMove11), (EN.Certificate.SharedKeys.v22812, maskMove12), (EN.Certificate.SharedKeys.v24633, maskMove37), (EN.Certificate.SharedKeys.v25643, maskMove38), (EN.Certificate.SharedKeys.v24763, maskMove39), (EN.Certificate.SharedKeys.v25786, maskMove40), (EN.Certificate.SharedKeys.v26063, maskMove13), (EN.Certificate.SharedKeys.v26118, maskMove14), (EN.Certificate.SharedKeys.v26599, maskMove15), (EN.Certificate.SharedKeys.v26665, maskMove16), (EN.Certificate.SharedKeys.v27446, maskMove53), (EN.Certificate.SharedKeys.v27476, maskMove54), (EN.Certificate.SharedKeys.v27481, maskMove55), (EN.Certificate.SharedKeys.v27746, maskMove56), (EN.Certificate.SharedKeys.v27759, maskMove25), (EN.Certificate.SharedKeys.v27790, maskMove26), (EN.Certificate.SharedKeys.v27849, maskMove27), (EN.Certificate.SharedKeys.v27915, maskMove28), (EN.Certificate.SharedKeys.v27765, maskMove45), (EN.Certificate.SharedKeys.v27851, maskMove46), (EN.Certificate.SharedKeys.v27796, maskMove47), (EN.Certificate.SharedKeys.v27917, maskMove48), (EN.Certificate.SharedKeys.v27954, maskMove29), (EN.Certificate.SharedKeys.v28012, maskMove30), (EN.Certificate.SharedKeys.v28014, maskMove31), (EN.Certificate.SharedKeys.v28063, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3722489) 67108864, #[(⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05002, maskMove0), (EN.Certificate.SharedKeys.v18058, maskMove57), (EN.Certificate.SharedKeys.v22084, maskMove58), (EN.Certificate.SharedKeys.v18280, maskMove59), (EN.Certificate.SharedKeys.v22233, maskMove60), (EN.Certificate.SharedKeys.v24628, maskMove17), (EN.Certificate.SharedKeys.v24758, maskMove18), (EN.Certificate.SharedKeys.v25644, maskMove19), (EN.Certificate.SharedKeys.v25789, maskMove20), (EN.Certificate.SharedKeys.v19023, maskMove41), (EN.Certificate.SharedKeys.v22716, maskMove42), (EN.Certificate.SharedKeys.v19205, maskMove43), (EN.Certificate.SharedKeys.v22817, maskMove44), (EN.Certificate.SharedKeys.v26069, maskMove21), (EN.Certificate.SharedKeys.v26605, maskMove22), (EN.Certificate.SharedKeys.v26124, maskMove23), (EN.Certificate.SharedKeys.v26671, maskMove24), (EN.Certificate.SharedKeys.v27446, maskMove53), (EN.Certificate.SharedKeys.v27476, maskMove54), (EN.Certificate.SharedKeys.v27481, maskMove55), (EN.Certificate.SharedKeys.v27746, maskMove56), (EN.Certificate.SharedKeys.v27759, maskMove25), (EN.Certificate.SharedKeys.v27790, maskMove26), (EN.Certificate.SharedKeys.v27849, maskMove27), (EN.Certificate.SharedKeys.v27915, maskMove28), (EN.Certificate.SharedKeys.v27765, maskMove45), (EN.Certificate.SharedKeys.v27851, maskMove46), (EN.Certificate.SharedKeys.v27796, maskMove47), (EN.Certificate.SharedKeys.v27917, maskMove48), (EN.Certificate.SharedKeys.v27954, maskMove29), (EN.Certificate.SharedKeys.v28012, maskMove30), (EN.Certificate.SharedKeys.v28014, maskMove31), (EN.Certificate.SharedKeys.v28063, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1405253) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00520, maskMove61), (EN.Certificate.SharedKeys.v01369, maskMove62), (EN.Certificate.SharedKeys.v01747, maskMove63), (EN.Certificate.SharedKeys.v02672, maskMove64), (EN.Certificate.SharedKeys.v03187, maskMove65), (EN.Certificate.SharedKeys.v02619, maskMove66), (EN.Certificate.SharedKeys.v03194, maskMove67), (EN.Certificate.SharedKeys.v03194, maskMove68), (EN.Certificate.SharedKeys.v03636, maskMove69)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1405253) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00520, maskMove61), (EN.Certificate.SharedKeys.v01369, maskMove62), (EN.Certificate.SharedKeys.v01747, maskMove63), (EN.Certificate.SharedKeys.v02672, maskMove64), (EN.Certificate.SharedKeys.v03187, maskMove65), (EN.Certificate.SharedKeys.v02619, maskMove66), (EN.Certificate.SharedKeys.v03194, maskMove67), (EN.Certificate.SharedKeys.v03194, maskMove68), (EN.Certificate.SharedKeys.v03636, maskMove69)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-147961) 33554432, #[(⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, maskMove61), (EN.Certificate.SharedKeys.v01363, maskMove70), (EN.Certificate.SharedKeys.v01747, maskMove63), (EN.Certificate.SharedKeys.v02613, maskMove71), (EN.Certificate.SharedKeys.v03187, maskMove65), (EN.Certificate.SharedKeys.v02672, maskMove72), (EN.Certificate.SharedKeys.v03194, maskMove67), (EN.Certificate.SharedKeys.v03187, maskMove73), (EN.Certificate.SharedKeys.v03636, maskMove69)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-147961) 33554432, #[(⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, maskMove61), (EN.Certificate.SharedKeys.v01363, maskMove70), (EN.Certificate.SharedKeys.v01747, maskMove63), (EN.Certificate.SharedKeys.v02613, maskMove71), (EN.Certificate.SharedKeys.v03187, maskMove65), (EN.Certificate.SharedKeys.v02672, maskMove72), (EN.Certificate.SharedKeys.v03194, maskMove67), (EN.Certificate.SharedKeys.v03187, maskMove73), (EN.Certificate.SharedKeys.v03636, maskMove69)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8825361) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01360, maskMove70), (EN.Certificate.SharedKeys.v05011, maskMove74), (EN.Certificate.SharedKeys.v05537, maskMove75), (EN.Certificate.SharedKeys.v06246, maskMove76), (EN.Certificate.SharedKeys.v06700, maskMove77), (EN.Certificate.SharedKeys.v07431, maskMove78), (EN.Certificate.SharedKeys.v08390, maskMove79), (EN.Certificate.SharedKeys.v09121, maskMove80), (EN.Certificate.SharedKeys.v09268, maskMove81), (EN.Certificate.SharedKeys.v09757, maskMove82), (EN.Certificate.SharedKeys.v09900, maskMove83), (EN.Certificate.SharedKeys.v10303, maskMove84), (EN.Certificate.SharedKeys.v10526, maskMove85), (EN.Certificate.SharedKeys.v10955, maskMove86), (EN.Certificate.SharedKeys.v11043, maskMove87), (EN.Certificate.SharedKeys.v11226, maskMove88), (EN.Certificate.SharedKeys.v11451, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1782783) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01369, maskMove70), (EN.Certificate.SharedKeys.v04095, maskMove90), (EN.Certificate.SharedKeys.v04346, maskMove91), (EN.Certificate.SharedKeys.v05537, maskMove75), (EN.Certificate.SharedKeys.v06700, maskMove77), (EN.Certificate.SharedKeys.v05563, maskMove92), (EN.Certificate.SharedKeys.v06724, maskMove93), (EN.Certificate.SharedKeys.v08390, maskMove79), (EN.Certificate.SharedKeys.v09268, maskMove81), (EN.Certificate.SharedKeys.v07265, maskMove94), (EN.Certificate.SharedKeys.v07810, maskMove95), (EN.Certificate.SharedKeys.v09900, maskMove83), (EN.Certificate.SharedKeys.v10526, maskMove85), (EN.Certificate.SharedKeys.v09934, maskMove96), (EN.Certificate.SharedKeys.v10567, maskMove97), (EN.Certificate.SharedKeys.v11043, maskMove87), (EN.Certificate.SharedKeys.v11451, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-135585) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01359, maskMove70), (EN.Certificate.SharedKeys.v05028, maskMove98), (EN.Certificate.SharedKeys.v05563, maskMove92), (EN.Certificate.SharedKeys.v06272, maskMove99), (EN.Certificate.SharedKeys.v06724, maskMove93), (EN.Certificate.SharedKeys.v07431, maskMove78), (EN.Certificate.SharedKeys.v08390, maskMove79), (EN.Certificate.SharedKeys.v09121, maskMove80), (EN.Certificate.SharedKeys.v09268, maskMove81), (EN.Certificate.SharedKeys.v09783, maskMove100), (EN.Certificate.SharedKeys.v09934, maskMove96), (EN.Certificate.SharedKeys.v10342, maskMove101), (EN.Certificate.SharedKeys.v10567, maskMove97), (EN.Certificate.SharedKeys.v10955, maskMove86), (EN.Certificate.SharedKeys.v11043, maskMove87), (EN.Certificate.SharedKeys.v11226, maskMove88), (EN.Certificate.SharedKeys.v11451, maskMove89)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4379879) 33554432, #[(⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01364, maskMove70), (EN.Certificate.SharedKeys.v04236, maskMove102), (EN.Certificate.SharedKeys.v04346, maskMove91), (EN.Certificate.SharedKeys.v06246, maskMove76), (EN.Certificate.SharedKeys.v06700, maskMove77), (EN.Certificate.SharedKeys.v06272, maskMove99), (EN.Certificate.SharedKeys.v06724, maskMove93), (EN.Certificate.SharedKeys.v09121, maskMove80), (EN.Certificate.SharedKeys.v09268, maskMove81), (EN.Certificate.SharedKeys.v07613, maskMove103), (EN.Certificate.SharedKeys.v07810, maskMove95), (EN.Certificate.SharedKeys.v10303, maskMove84), (EN.Certificate.SharedKeys.v10526, maskMove85), (EN.Certificate.SharedKeys.v10342, maskMove101), (EN.Certificate.SharedKeys.v10567, maskMove97), (EN.Certificate.SharedKeys.v11226, maskMove88), (EN.Certificate.SharedKeys.v11451, maskMove89)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2438309) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01358, maskMove70), (EN.Certificate.SharedKeys.v07059, maskMove104), (EN.Certificate.SharedKeys.v07265, maskMove94), (EN.Certificate.SharedKeys.v07613, maskMove103), (EN.Certificate.SharedKeys.v07810, maskMove95), (EN.Certificate.SharedKeys.v09757, maskMove82), (EN.Certificate.SharedKeys.v09900, maskMove83), (EN.Certificate.SharedKeys.v10303, maskMove84), (EN.Certificate.SharedKeys.v10526, maskMove85), (EN.Certificate.SharedKeys.v09783, maskMove100), (EN.Certificate.SharedKeys.v09934, maskMove96), (EN.Certificate.SharedKeys.v10342, maskMove101), (EN.Certificate.SharedKeys.v10567, maskMove97), (EN.Certificate.SharedKeys.v10955, maskMove86), (EN.Certificate.SharedKeys.v11043, maskMove87), (EN.Certificate.SharedKeys.v11226, maskMove88), (EN.Certificate.SharedKeys.v11451, maskMove89)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1447155) 67108864, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39538, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05011, maskMove105), (EN.Certificate.SharedKeys.v16265, maskMove106), (EN.Certificate.SharedKeys.v16916, maskMove107), (EN.Certificate.SharedKeys.v17060, maskMove2), (EN.Certificate.SharedKeys.v18475, maskMove4), (EN.Certificate.SharedKeys.v18025, maskMove34), (EN.Certificate.SharedKeys.v18475, maskMove36), (EN.Certificate.SharedKeys.v21932, maskMove6), (EN.Certificate.SharedKeys.v22552, maskMove8), (EN.Certificate.SharedKeys.v18281, maskMove50), (EN.Certificate.SharedKeys.v22231, maskMove52), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v25646, maskMove38), (EN.Certificate.SharedKeys.v25792, maskMove40), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v22083, maskMove58), (EN.Certificate.SharedKeys.v22231, maskMove60), (EN.Certificate.SharedKeys.v24762, maskMove18), (EN.Certificate.SharedKeys.v25792, maskMove20), (EN.Certificate.SharedKeys.v22714, maskMove42), (EN.Certificate.SharedKeys.v22815, maskMove44), (EN.Certificate.SharedKeys.v26606, maskMove22), (EN.Certificate.SharedKeys.v26672, maskMove24), (EN.Certificate.SharedKeys.v27480, maskMove54), (EN.Certificate.SharedKeys.v27747, maskMove56), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27852, maskMove46), (EN.Certificate.SharedKeys.v27918, maskMove48), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28064, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1447155) 67108864, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05011, maskMove105), (EN.Certificate.SharedKeys.v16265, maskMove106), (EN.Certificate.SharedKeys.v16916, maskMove107), (EN.Certificate.SharedKeys.v17060, maskMove2), (EN.Certificate.SharedKeys.v18475, maskMove4), (EN.Certificate.SharedKeys.v18025, maskMove34), (EN.Certificate.SharedKeys.v18475, maskMove36), (EN.Certificate.SharedKeys.v21932, maskMove6), (EN.Certificate.SharedKeys.v22552, maskMove8), (EN.Certificate.SharedKeys.v18281, maskMove50), (EN.Certificate.SharedKeys.v22231, maskMove52), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v25646, maskMove38), (EN.Certificate.SharedKeys.v25792, maskMove40), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v22083, maskMove58), (EN.Certificate.SharedKeys.v22231, maskMove60), (EN.Certificate.SharedKeys.v24762, maskMove18), (EN.Certificate.SharedKeys.v25792, maskMove20), (EN.Certificate.SharedKeys.v22714, maskMove42), (EN.Certificate.SharedKeys.v22815, maskMove44), (EN.Certificate.SharedKeys.v26606, maskMove22), (EN.Certificate.SharedKeys.v26672, maskMove24), (EN.Certificate.SharedKeys.v27480, maskMove54), (EN.Certificate.SharedKeys.v27747, maskMove56), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27852, maskMove46), (EN.Certificate.SharedKeys.v27918, maskMove48), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28064, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-143789) 1048576, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05010, maskMove105), (EN.Certificate.SharedKeys.v16863, maskMove1), (EN.Certificate.SharedKeys.v17060, maskMove2), (EN.Certificate.SharedKeys.v18025, maskMove3), (EN.Certificate.SharedKeys.v18475, maskMove4), (EN.Certificate.SharedKeys.v21804, maskMove5), (EN.Certificate.SharedKeys.v21932, maskMove6), (EN.Certificate.SharedKeys.v21932, maskMove7), (EN.Certificate.SharedKeys.v22552, maskMove8), (EN.Certificate.SharedKeys.v19022, maskMove9), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22714, maskMove11), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v26068, maskMove13), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26606, maskMove15), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v24632, maskMove17), (EN.Certificate.SharedKeys.v24762, maskMove18), (EN.Certificate.SharedKeys.v25646, maskMove19), (EN.Certificate.SharedKeys.v25792, maskMove20), (EN.Certificate.SharedKeys.v26068, maskMove21), (EN.Certificate.SharedKeys.v26606, maskMove22), (EN.Certificate.SharedKeys.v26123, maskMove23), (EN.Certificate.SharedKeys.v26672, maskMove24), (EN.Certificate.SharedKeys.v27764, maskMove25), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27852, maskMove27), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27955, maskMove29), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28015, maskMove31), (EN.Certificate.SharedKeys.v28064, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04720
end
