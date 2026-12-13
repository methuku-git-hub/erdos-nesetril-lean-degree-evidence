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
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P029

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04736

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
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 310
  destination := 62
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 822
  destination := 126
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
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
  source := 630
  destination := 221
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 566
  destination := 62
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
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
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-143789) 1048576, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05010, maskMove0), (EN.Certificate.SharedKeys.v16863, maskMove1), (EN.Certificate.SharedKeys.v17060, maskMove2), (EN.Certificate.SharedKeys.v18025, maskMove3), (EN.Certificate.SharedKeys.v18475, maskMove4), (EN.Certificate.SharedKeys.v21804, maskMove5), (EN.Certificate.SharedKeys.v21932, maskMove6), (EN.Certificate.SharedKeys.v21932, maskMove7), (EN.Certificate.SharedKeys.v22552, maskMove8), (EN.Certificate.SharedKeys.v19022, maskMove9), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22714, maskMove11), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v26068, maskMove13), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26606, maskMove15), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v24632, maskMove17), (EN.Certificate.SharedKeys.v24762, maskMove18), (EN.Certificate.SharedKeys.v25646, maskMove19), (EN.Certificate.SharedKeys.v25792, maskMove20), (EN.Certificate.SharedKeys.v26068, maskMove21), (EN.Certificate.SharedKeys.v26606, maskMove22), (EN.Certificate.SharedKeys.v26123, maskMove23), (EN.Certificate.SharedKeys.v26672, maskMove24), (EN.Certificate.SharedKeys.v27764, maskMove25), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27852, maskMove27), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27955, maskMove29), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28015, maskMove31), (EN.Certificate.SharedKeys.v28064, maskMove32)]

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
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5158577) 67108864, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05009, maskMove0), (EN.Certificate.SharedKeys.v18061, maskMove33), (EN.Certificate.SharedKeys.v18281, maskMove34), (EN.Certificate.SharedKeys.v22083, maskMove35), (EN.Certificate.SharedKeys.v22231, maskMove36), (EN.Certificate.SharedKeys.v19022, maskMove9), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22714, maskMove11), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v24632, maskMove37), (EN.Certificate.SharedKeys.v25646, maskMove38), (EN.Certificate.SharedKeys.v24762, maskMove39), (EN.Certificate.SharedKeys.v25792, maskMove40), (EN.Certificate.SharedKeys.v26068, maskMove13), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26606, maskMove15), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v27448, maskMove41), (EN.Certificate.SharedKeys.v27480, maskMove42), (EN.Certificate.SharedKeys.v27480, maskMove43), (EN.Certificate.SharedKeys.v27747, maskMove44), (EN.Certificate.SharedKeys.v27764, maskMove25), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27852, maskMove27), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27764, maskMove45), (EN.Certificate.SharedKeys.v27852, maskMove46), (EN.Certificate.SharedKeys.v27795, maskMove47), (EN.Certificate.SharedKeys.v27918, maskMove48), (EN.Certificate.SharedKeys.v27955, maskMove29), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28015, maskMove31), (EN.Certificate.SharedKeys.v28064, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5158577) 67108864, #[(⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05009, maskMove0), (EN.Certificate.SharedKeys.v18061, maskMove33), (EN.Certificate.SharedKeys.v18281, maskMove34), (EN.Certificate.SharedKeys.v22083, maskMove35), (EN.Certificate.SharedKeys.v22231, maskMove36), (EN.Certificate.SharedKeys.v19022, maskMove9), (EN.Certificate.SharedKeys.v19204, maskMove10), (EN.Certificate.SharedKeys.v22714, maskMove11), (EN.Certificate.SharedKeys.v22815, maskMove12), (EN.Certificate.SharedKeys.v24632, maskMove37), (EN.Certificate.SharedKeys.v25646, maskMove38), (EN.Certificate.SharedKeys.v24762, maskMove39), (EN.Certificate.SharedKeys.v25792, maskMove40), (EN.Certificate.SharedKeys.v26068, maskMove13), (EN.Certificate.SharedKeys.v26123, maskMove14), (EN.Certificate.SharedKeys.v26606, maskMove15), (EN.Certificate.SharedKeys.v26672, maskMove16), (EN.Certificate.SharedKeys.v27448, maskMove41), (EN.Certificate.SharedKeys.v27480, maskMove42), (EN.Certificate.SharedKeys.v27480, maskMove43), (EN.Certificate.SharedKeys.v27747, maskMove44), (EN.Certificate.SharedKeys.v27764, maskMove25), (EN.Certificate.SharedKeys.v27795, maskMove26), (EN.Certificate.SharedKeys.v27852, maskMove27), (EN.Certificate.SharedKeys.v27918, maskMove28), (EN.Certificate.SharedKeys.v27764, maskMove45), (EN.Certificate.SharedKeys.v27852, maskMove46), (EN.Certificate.SharedKeys.v27795, maskMove47), (EN.Certificate.SharedKeys.v27918, maskMove48), (EN.Certificate.SharedKeys.v27955, maskMove29), (EN.Certificate.SharedKeys.v28015, maskMove30), (EN.Certificate.SharedKeys.v28015, maskMove31), (EN.Certificate.SharedKeys.v28064, maskMove32)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1185859) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00484, maskMove49), (EN.Certificate.SharedKeys.v01289, maskMove50), (EN.Certificate.SharedKeys.v02562, maskMove51), (EN.Certificate.SharedKeys.v02639, maskMove52), (EN.Certificate.SharedKeys.v03102, maskMove53), (EN.Certificate.SharedKeys.v01706, maskMove54), (EN.Certificate.SharedKeys.v03105, maskMove55), (EN.Certificate.SharedKeys.v03231, maskMove56), (EN.Certificate.SharedKeys.v03610, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-945041) 33554432, #[(⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00485, maskMove49), (EN.Certificate.SharedKeys.v01427, maskMove58), (EN.Certificate.SharedKeys.v01703, maskMove59), (EN.Certificate.SharedKeys.v02639, maskMove52), (EN.Certificate.SharedKeys.v03102, maskMove53), (EN.Certificate.SharedKeys.v02782, maskMove60), (EN.Certificate.SharedKeys.v03226, maskMove61), (EN.Certificate.SharedKeys.v03231, maskMove56), (EN.Certificate.SharedKeys.v03610, maskMove57)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-457027) 16777216, #[(⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00483, maskMove49), (EN.Certificate.SharedKeys.v01421, maskMove62), (EN.Certificate.SharedKeys.v02628, maskMove63), (EN.Certificate.SharedKeys.v02782, maskMove60), (EN.Certificate.SharedKeys.v03226, maskMove61), (EN.Certificate.SharedKeys.v01706, maskMove54), (EN.Certificate.SharedKeys.v03105, maskMove55), (EN.Certificate.SharedKeys.v03231, maskMove56), (EN.Certificate.SharedKeys.v03610, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4954785) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00487, maskMove64), (EN.Certificate.SharedKeys.v01285, maskMove65), (EN.Certificate.SharedKeys.v01703, maskMove59), (EN.Certificate.SharedKeys.v02562, maskMove51), (EN.Certificate.SharedKeys.v03102, maskMove53), (EN.Certificate.SharedKeys.v02628, maskMove63), (EN.Certificate.SharedKeys.v03226, maskMove61), (EN.Certificate.SharedKeys.v03105, maskMove55), (EN.Certificate.SharedKeys.v03610, maskMove57)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236275) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01418, maskMove65), (EN.Certificate.SharedKeys.v05018, maskMove66), (EN.Certificate.SharedKeys.v05649, maskMove67), (EN.Certificate.SharedKeys.v06337, maskMove68), (EN.Certificate.SharedKeys.v06770, maskMove69), (EN.Certificate.SharedKeys.v07444, maskMove70), (EN.Certificate.SharedKeys.v08470, maskMove71), (EN.Certificate.SharedKeys.v09157, maskMove72), (EN.Certificate.SharedKeys.v09348, maskMove73), (EN.Certificate.SharedKeys.v09764, maskMove74), (EN.Certificate.SharedKeys.v10033, maskMove75), (EN.Certificate.SharedKeys.v10376, maskMove76), (EN.Certificate.SharedKeys.v10708, maskMove77), (EN.Certificate.SharedKeys.v10961, maskMove78), (EN.Certificate.SharedKeys.v11068, maskMove79), (EN.Certificate.SharedKeys.v11246, maskMove80), (EN.Certificate.SharedKeys.v11471, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1389563) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01427, maskMove65), (EN.Certificate.SharedKeys.v04119, maskMove82), (EN.Certificate.SharedKeys.v04363, maskMove83), (EN.Certificate.SharedKeys.v05649, maskMove67), (EN.Certificate.SharedKeys.v06770, maskMove69), (EN.Certificate.SharedKeys.v05682, maskMove84), (EN.Certificate.SharedKeys.v06795, maskMove85), (EN.Certificate.SharedKeys.v08470, maskMove71), (EN.Certificate.SharedKeys.v09348, maskMove73), (EN.Certificate.SharedKeys.v07277, maskMove86), (EN.Certificate.SharedKeys.v07843, maskMove87), (EN.Certificate.SharedKeys.v10033, maskMove75), (EN.Certificate.SharedKeys.v10708, maskMove77), (EN.Certificate.SharedKeys.v10046, maskMove88), (EN.Certificate.SharedKeys.v10721, maskMove89), (EN.Certificate.SharedKeys.v11068, maskMove79), (EN.Certificate.SharedKeys.v11471, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1706367) 33554432, #[(⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01417, maskMove65), (EN.Certificate.SharedKeys.v05064, maskMove90), (EN.Certificate.SharedKeys.v05682, maskMove84), (EN.Certificate.SharedKeys.v06384, maskMove91), (EN.Certificate.SharedKeys.v06795, maskMove85), (EN.Certificate.SharedKeys.v07444, maskMove70), (EN.Certificate.SharedKeys.v08470, maskMove71), (EN.Certificate.SharedKeys.v09157, maskMove72), (EN.Certificate.SharedKeys.v09348, maskMove73), (EN.Certificate.SharedKeys.v09793, maskMove92), (EN.Certificate.SharedKeys.v10046, maskMove88), (EN.Certificate.SharedKeys.v10400, maskMove93), (EN.Certificate.SharedKeys.v10721, maskMove89), (EN.Certificate.SharedKeys.v10961, maskMove78), (EN.Certificate.SharedKeys.v11068, maskMove79), (EN.Certificate.SharedKeys.v11246, maskMove80), (EN.Certificate.SharedKeys.v11471, maskMove81)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2553981) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01422, maskMove65), (EN.Certificate.SharedKeys.v04213, maskMove94), (EN.Certificate.SharedKeys.v04363, maskMove83), (EN.Certificate.SharedKeys.v06337, maskMove68), (EN.Certificate.SharedKeys.v06770, maskMove69), (EN.Certificate.SharedKeys.v06384, maskMove91), (EN.Certificate.SharedKeys.v06795, maskMove85), (EN.Certificate.SharedKeys.v09157, maskMove72), (EN.Certificate.SharedKeys.v09348, maskMove73), (EN.Certificate.SharedKeys.v07596, maskMove95), (EN.Certificate.SharedKeys.v07843, maskMove87), (EN.Certificate.SharedKeys.v10376, maskMove76), (EN.Certificate.SharedKeys.v10708, maskMove77), (EN.Certificate.SharedKeys.v10400, maskMove93), (EN.Certificate.SharedKeys.v10721, maskMove89), (EN.Certificate.SharedKeys.v11246, maskMove80), (EN.Certificate.SharedKeys.v11471, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-36025) 33554432, #[(⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01416, maskMove65), (EN.Certificate.SharedKeys.v07073, maskMove96), (EN.Certificate.SharedKeys.v07277, maskMove86), (EN.Certificate.SharedKeys.v07596, maskMove95), (EN.Certificate.SharedKeys.v07843, maskMove87), (EN.Certificate.SharedKeys.v09764, maskMove74), (EN.Certificate.SharedKeys.v10033, maskMove75), (EN.Certificate.SharedKeys.v10376, maskMove76), (EN.Certificate.SharedKeys.v10708, maskMove77), (EN.Certificate.SharedKeys.v09793, maskMove92), (EN.Certificate.SharedKeys.v10046, maskMove88), (EN.Certificate.SharedKeys.v10400, maskMove93), (EN.Certificate.SharedKeys.v10721, maskMove89), (EN.Certificate.SharedKeys.v10961, maskMove78), (EN.Certificate.SharedKeys.v11068, maskMove79), (EN.Certificate.SharedKeys.v11246, maskMove80), (EN.Certificate.SharedKeys.v11471, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2051497) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01289, maskMove65), (EN.Certificate.SharedKeys.v04070, maskMove82), (EN.Certificate.SharedKeys.v04320, maskMove97), (EN.Certificate.SharedKeys.v05493, maskMove67), (EN.Certificate.SharedKeys.v06657, maskMove69), (EN.Certificate.SharedKeys.v05544, maskMove84), (EN.Certificate.SharedKeys.v06713, maskMove98), (EN.Certificate.SharedKeys.v08341, maskMove71), (EN.Certificate.SharedKeys.v09219, maskMove73), (EN.Certificate.SharedKeys.v07247, maskMove86), (EN.Certificate.SharedKeys.v07782, maskMove87), (EN.Certificate.SharedKeys.v09857, maskMove75), (EN.Certificate.SharedKeys.v10476, maskMove77), (EN.Certificate.SharedKeys.v09907, maskMove88), (EN.Certificate.SharedKeys.v10533, maskMove89), (EN.Certificate.SharedKeys.v10997, maskMove79), (EN.Certificate.SharedKeys.v11423, maskMove81)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-581873) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01277, maskMove65), (EN.Certificate.SharedKeys.v05017, maskMove90), (EN.Certificate.SharedKeys.v05544, maskMove84), (EN.Certificate.SharedKeys.v06260, maskMove91), (EN.Certificate.SharedKeys.v06713, maskMove98), (EN.Certificate.SharedKeys.v07411, maskMove70), (EN.Certificate.SharedKeys.v08341, maskMove71), (EN.Certificate.SharedKeys.v09090, maskMove72), (EN.Certificate.SharedKeys.v09219, maskMove73), (EN.Certificate.SharedKeys.v09761, maskMove99), (EN.Certificate.SharedKeys.v09907, maskMove88), (EN.Certificate.SharedKeys.v10310, maskMove100), (EN.Certificate.SharedKeys.v10533, maskMove89), (EN.Certificate.SharedKeys.v10931, maskMove101), (EN.Certificate.SharedKeys.v10997, maskMove79), (EN.Certificate.SharedKeys.v11198, maskMove80), (EN.Certificate.SharedKeys.v11423, maskMove81)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-230997) 16777216, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01284, maskMove65), (EN.Certificate.SharedKeys.v04212, maskMove102), (EN.Certificate.SharedKeys.v04320, maskMove97), (EN.Certificate.SharedKeys.v06209, maskMove68), (EN.Certificate.SharedKeys.v06657, maskMove69), (EN.Certificate.SharedKeys.v06260, maskMove91), (EN.Certificate.SharedKeys.v06713, maskMove98), (EN.Certificate.SharedKeys.v09090, maskMove72), (EN.Certificate.SharedKeys.v09219, maskMove73), (EN.Certificate.SharedKeys.v07595, maskMove103), (EN.Certificate.SharedKeys.v07782, maskMove87), (EN.Certificate.SharedKeys.v10277, maskMove76), (EN.Certificate.SharedKeys.v10476, maskMove77), (EN.Certificate.SharedKeys.v10310, maskMove100), (EN.Certificate.SharedKeys.v10533, maskMove89), (EN.Certificate.SharedKeys.v11198, maskMove80), (EN.Certificate.SharedKeys.v11423, maskMove81)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (669213) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01280, maskMove65), (EN.Certificate.SharedKeys.v04992, maskMove104), (EN.Certificate.SharedKeys.v05493, maskMove67), (EN.Certificate.SharedKeys.v06209, maskMove68), (EN.Certificate.SharedKeys.v06657, maskMove69), (EN.Certificate.SharedKeys.v07411, maskMove70), (EN.Certificate.SharedKeys.v08341, maskMove71), (EN.Certificate.SharedKeys.v09090, maskMove72), (EN.Certificate.SharedKeys.v09219, maskMove73), (EN.Certificate.SharedKeys.v09745, maskMove105), (EN.Certificate.SharedKeys.v09857, maskMove75), (EN.Certificate.SharedKeys.v10277, maskMove76), (EN.Certificate.SharedKeys.v10476, maskMove77), (EN.Certificate.SharedKeys.v10931, maskMove101), (EN.Certificate.SharedKeys.v10997, maskMove79), (EN.Certificate.SharedKeys.v11198, maskMove80), (EN.Certificate.SharedKeys.v11423, maskMove81)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04752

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
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-653341) 8388608, #[(⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01276, maskMove0), (EN.Certificate.SharedKeys.v07038, maskMove1), (EN.Certificate.SharedKeys.v07247, maskMove2), (EN.Certificate.SharedKeys.v07595, maskMove3), (EN.Certificate.SharedKeys.v07782, maskMove4), (EN.Certificate.SharedKeys.v09745, maskMove5), (EN.Certificate.SharedKeys.v09857, maskMove6), (EN.Certificate.SharedKeys.v10277, maskMove7), (EN.Certificate.SharedKeys.v10476, maskMove8), (EN.Certificate.SharedKeys.v09761, maskMove9), (EN.Certificate.SharedKeys.v09907, maskMove10), (EN.Certificate.SharedKeys.v10310, maskMove11), (EN.Certificate.SharedKeys.v10533, maskMove12), (EN.Certificate.SharedKeys.v10931, maskMove13), (EN.Certificate.SharedKeys.v10997, maskMove14), (EN.Certificate.SharedKeys.v11198, maskMove15), (EN.Certificate.SharedKeys.v11423, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-309109) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05018, maskMove17), (EN.Certificate.SharedKeys.v16266, maskMove18), (EN.Certificate.SharedKeys.v16917, maskMove19), (EN.Certificate.SharedKeys.v17062, maskMove20), (EN.Certificate.SharedKeys.v18484, maskMove21), (EN.Certificate.SharedKeys.v18027, maskMove22), (EN.Certificate.SharedKeys.v18497, maskMove23), (EN.Certificate.SharedKeys.v21934, maskMove24), (EN.Certificate.SharedKeys.v22562, maskMove25), (EN.Certificate.SharedKeys.v18282, maskMove26), (EN.Certificate.SharedKeys.v22243, maskMove27), (EN.Certificate.SharedKeys.v19207, maskMove28), (EN.Certificate.SharedKeys.v22819, maskMove29), (EN.Certificate.SharedKeys.v25647, maskMove30), (EN.Certificate.SharedKeys.v25802, maskMove31), (EN.Certificate.SharedKeys.v26125, maskMove32), (EN.Certificate.SharedKeys.v26673, maskMove33), (EN.Certificate.SharedKeys.v22097, maskMove34), (EN.Certificate.SharedKeys.v22256, maskMove35), (EN.Certificate.SharedKeys.v24780, maskMove36), (EN.Certificate.SharedKeys.v25823, maskMove37), (EN.Certificate.SharedKeys.v22733, maskMove38), (EN.Certificate.SharedKeys.v22830, maskMove39), (EN.Certificate.SharedKeys.v26646, maskMove40), (EN.Certificate.SharedKeys.v26712, maskMove41), (EN.Certificate.SharedKeys.v27482, maskMove42), (EN.Certificate.SharedKeys.v27748, maskMove43), (EN.Certificate.SharedKeys.v27797, maskMove44), (EN.Certificate.SharedKeys.v27919, maskMove45), (EN.Certificate.SharedKeys.v27862, maskMove46), (EN.Certificate.SharedKeys.v27928, maskMove47), (EN.Certificate.SharedKeys.v28016, maskMove48), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4304557) 67108864, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05017, maskMove17), (EN.Certificate.SharedKeys.v16276, maskMove50), (EN.Certificate.SharedKeys.v16917, maskMove19), (EN.Certificate.SharedKeys.v18045, maskMove51), (EN.Certificate.SharedKeys.v18484, maskMove21), (EN.Certificate.SharedKeys.v17073, maskMove52), (EN.Certificate.SharedKeys.v18497, maskMove23), (EN.Certificate.SharedKeys.v21947, maskMove53), (EN.Certificate.SharedKeys.v22562, maskMove25), (EN.Certificate.SharedKeys.v22086, maskMove54), (EN.Certificate.SharedKeys.v22243, maskMove27), (EN.Certificate.SharedKeys.v22718, maskMove55), (EN.Certificate.SharedKeys.v22819, maskMove29), (EN.Certificate.SharedKeys.v24786, maskMove56), (EN.Certificate.SharedKeys.v25802, maskMove31), (EN.Certificate.SharedKeys.v26607, maskMove57), (EN.Certificate.SharedKeys.v26673, maskMove33), (EN.Certificate.SharedKeys.v18292, maskMove58), (EN.Certificate.SharedKeys.v22256, maskMove35), (EN.Certificate.SharedKeys.v25659, maskMove59), (EN.Certificate.SharedKeys.v25823, maskMove37), (EN.Certificate.SharedKeys.v19216, maskMove60), (EN.Certificate.SharedKeys.v22830, maskMove39), (EN.Certificate.SharedKeys.v26155, maskMove61), (EN.Certificate.SharedKeys.v26712, maskMove41), (EN.Certificate.SharedKeys.v27504, maskMove62), (EN.Certificate.SharedKeys.v27748, maskMove43), (EN.Certificate.SharedKeys.v27853, maskMove63), (EN.Certificate.SharedKeys.v27919, maskMove45), (EN.Certificate.SharedKeys.v27809, maskMove64), (EN.Certificate.SharedKeys.v27928, maskMove47), (EN.Certificate.SharedKeys.v28025, maskMove65), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-917585) 8388608, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05016, maskMove17), (EN.Certificate.SharedKeys.v16866, maskMove66), (EN.Certificate.SharedKeys.v17062, maskMove20), (EN.Certificate.SharedKeys.v18045, maskMove51), (EN.Certificate.SharedKeys.v18484, maskMove21), (EN.Certificate.SharedKeys.v21806, maskMove67), (EN.Certificate.SharedKeys.v21934, maskMove24), (EN.Certificate.SharedKeys.v21947, maskMove53), (EN.Certificate.SharedKeys.v22562, maskMove25), (EN.Certificate.SharedKeys.v19025, maskMove68), (EN.Certificate.SharedKeys.v19207, maskMove28), (EN.Certificate.SharedKeys.v22718, maskMove55), (EN.Certificate.SharedKeys.v22819, maskMove29), (EN.Certificate.SharedKeys.v26070, maskMove69), (EN.Certificate.SharedKeys.v26125, maskMove32), (EN.Certificate.SharedKeys.v26607, maskMove57), (EN.Certificate.SharedKeys.v26673, maskMove33), (EN.Certificate.SharedKeys.v24641, maskMove70), (EN.Certificate.SharedKeys.v24780, maskMove36), (EN.Certificate.SharedKeys.v25659, maskMove59), (EN.Certificate.SharedKeys.v25823, maskMove37), (EN.Certificate.SharedKeys.v26100, maskMove71), (EN.Certificate.SharedKeys.v26646, maskMove40), (EN.Certificate.SharedKeys.v26155, maskMove61), (EN.Certificate.SharedKeys.v26712, maskMove41), (EN.Certificate.SharedKeys.v27766, maskMove72), (EN.Certificate.SharedKeys.v27797, maskMove44), (EN.Certificate.SharedKeys.v27853, maskMove63), (EN.Certificate.SharedKeys.v27919, maskMove45), (EN.Certificate.SharedKeys.v27956, maskMove73), (EN.Certificate.SharedKeys.v28016, maskMove48), (EN.Certificate.SharedKeys.v28025, maskMove65), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-178649) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05015, maskMove17), (EN.Certificate.SharedKeys.v16859, maskMove74), (EN.Certificate.SharedKeys.v18027, maskMove22), (EN.Certificate.SharedKeys.v17073, maskMove52), (EN.Certificate.SharedKeys.v18497, maskMove23), (EN.Certificate.SharedKeys.v21806, maskMove67), (EN.Certificate.SharedKeys.v21934, maskMove24), (EN.Certificate.SharedKeys.v21947, maskMove53), (EN.Certificate.SharedKeys.v22562, maskMove25), (EN.Certificate.SharedKeys.v24627, maskMove75), (EN.Certificate.SharedKeys.v25647, maskMove30), (EN.Certificate.SharedKeys.v24786, maskMove56), (EN.Certificate.SharedKeys.v25802, maskMove31), (EN.Certificate.SharedKeys.v26070, maskMove69), (EN.Certificate.SharedKeys.v26125, maskMove32), (EN.Certificate.SharedKeys.v26607, maskMove57), (EN.Certificate.SharedKeys.v26673, maskMove33), (EN.Certificate.SharedKeys.v19038, maskMove76), (EN.Certificate.SharedKeys.v22733, maskMove38), (EN.Certificate.SharedKeys.v19216, maskMove60), (EN.Certificate.SharedKeys.v22830, maskMove39), (EN.Certificate.SharedKeys.v26100, maskMove71), (EN.Certificate.SharedKeys.v26646, maskMove40), (EN.Certificate.SharedKeys.v26155, maskMove61), (EN.Certificate.SharedKeys.v26712, maskMove41), (EN.Certificate.SharedKeys.v27778, maskMove77), (EN.Certificate.SharedKeys.v27862, maskMove46), (EN.Certificate.SharedKeys.v27809, maskMove64), (EN.Certificate.SharedKeys.v27928, maskMove47), (EN.Certificate.SharedKeys.v27956, maskMove73), (EN.Certificate.SharedKeys.v28016, maskMove48), (EN.Certificate.SharedKeys.v28025, maskMove65), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1656749) 67108864, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05014, maskMove17), (EN.Certificate.SharedKeys.v18062, maskMove78), (EN.Certificate.SharedKeys.v18282, maskMove26), (EN.Certificate.SharedKeys.v22086, maskMove54), (EN.Certificate.SharedKeys.v22243, maskMove27), (EN.Certificate.SharedKeys.v19025, maskMove68), (EN.Certificate.SharedKeys.v19207, maskMove28), (EN.Certificate.SharedKeys.v22718, maskMove55), (EN.Certificate.SharedKeys.v22819, maskMove29), (EN.Certificate.SharedKeys.v24627, maskMove75), (EN.Certificate.SharedKeys.v25647, maskMove30), (EN.Certificate.SharedKeys.v24786, maskMove56), (EN.Certificate.SharedKeys.v25802, maskMove31), (EN.Certificate.SharedKeys.v26070, maskMove69), (EN.Certificate.SharedKeys.v26125, maskMove32), (EN.Certificate.SharedKeys.v26607, maskMove57), (EN.Certificate.SharedKeys.v26673, maskMove33), (EN.Certificate.SharedKeys.v27449, maskMove79), (EN.Certificate.SharedKeys.v27482, maskMove42), (EN.Certificate.SharedKeys.v27504, maskMove62), (EN.Certificate.SharedKeys.v27748, maskMove43), (EN.Certificate.SharedKeys.v27766, maskMove72), (EN.Certificate.SharedKeys.v27797, maskMove44), (EN.Certificate.SharedKeys.v27853, maskMove63), (EN.Certificate.SharedKeys.v27919, maskMove45), (EN.Certificate.SharedKeys.v27778, maskMove77), (EN.Certificate.SharedKeys.v27862, maskMove46), (EN.Certificate.SharedKeys.v27809, maskMove64), (EN.Certificate.SharedKeys.v27928, maskMove47), (EN.Certificate.SharedKeys.v27956, maskMove73), (EN.Certificate.SharedKeys.v28016, maskMove48), (EN.Certificate.SharedKeys.v28025, maskMove65), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (179255) 4194304, #[(⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05013, maskMove17), (EN.Certificate.SharedKeys.v18080, maskMove80), (EN.Certificate.SharedKeys.v22097, maskMove34), (EN.Certificate.SharedKeys.v18292, maskMove58), (EN.Certificate.SharedKeys.v22256, maskMove35), (EN.Certificate.SharedKeys.v24641, maskMove70), (EN.Certificate.SharedKeys.v24780, maskMove36), (EN.Certificate.SharedKeys.v25659, maskMove59), (EN.Certificate.SharedKeys.v25823, maskMove37), (EN.Certificate.SharedKeys.v19038, maskMove76), (EN.Certificate.SharedKeys.v22733, maskMove38), (EN.Certificate.SharedKeys.v19216, maskMove60), (EN.Certificate.SharedKeys.v22830, maskMove39), (EN.Certificate.SharedKeys.v26100, maskMove71), (EN.Certificate.SharedKeys.v26646, maskMove40), (EN.Certificate.SharedKeys.v26155, maskMove61), (EN.Certificate.SharedKeys.v26712, maskMove41), (EN.Certificate.SharedKeys.v27449, maskMove79), (EN.Certificate.SharedKeys.v27482, maskMove42), (EN.Certificate.SharedKeys.v27504, maskMove62), (EN.Certificate.SharedKeys.v27748, maskMove43), (EN.Certificate.SharedKeys.v27766, maskMove72), (EN.Certificate.SharedKeys.v27797, maskMove44), (EN.Certificate.SharedKeys.v27853, maskMove63), (EN.Certificate.SharedKeys.v27919, maskMove45), (EN.Certificate.SharedKeys.v27778, maskMove77), (EN.Certificate.SharedKeys.v27862, maskMove46), (EN.Certificate.SharedKeys.v27809, maskMove64), (EN.Certificate.SharedKeys.v27928, maskMove47), (EN.Certificate.SharedKeys.v27956, maskMove73), (EN.Certificate.SharedKeys.v28016, maskMove48), (EN.Certificate.SharedKeys.v28025, maskMove65), (EN.Certificate.SharedKeys.v28065, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (441555) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01326, maskMove0), (EN.Certificate.SharedKeys.v04082, maskMove81), (EN.Certificate.SharedKeys.v04332, maskMove82), (EN.Certificate.SharedKeys.v05514, maskMove83), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v05558, maskMove85), (EN.Certificate.SharedKeys.v06719, maskMove86), (EN.Certificate.SharedKeys.v08361, maskMove87), (EN.Certificate.SharedKeys.v09232, maskMove88), (EN.Certificate.SharedKeys.v07227, maskMove2), (EN.Certificate.SharedKeys.v07756, maskMove4), (EN.Certificate.SharedKeys.v09871, maskMove6), (EN.Certificate.SharedKeys.v10490, maskMove8), (EN.Certificate.SharedKeys.v09914, maskMove10), (EN.Certificate.SharedKeys.v10540, maskMove12), (EN.Certificate.SharedKeys.v11010, maskMove14), (EN.Certificate.SharedKeys.v11436, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1199749) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01314, maskMove0), (EN.Certificate.SharedKeys.v05024, maskMove89), (EN.Certificate.SharedKeys.v05558, maskMove85), (EN.Certificate.SharedKeys.v06267, maskMove90), (EN.Certificate.SharedKeys.v06719, maskMove86), (EN.Certificate.SharedKeys.v07436, maskMove91), (EN.Certificate.SharedKeys.v08361, maskMove87), (EN.Certificate.SharedKeys.v09101, maskMove92), (EN.Certificate.SharedKeys.v09232, maskMove88), (EN.Certificate.SharedKeys.v09767, maskMove93), (EN.Certificate.SharedKeys.v09914, maskMove10), (EN.Certificate.SharedKeys.v10316, maskMove94), (EN.Certificate.SharedKeys.v10540, maskMove12), (EN.Certificate.SharedKeys.v10941, maskMove13), (EN.Certificate.SharedKeys.v11010, maskMove14), (EN.Certificate.SharedKeys.v11211, maskMove15), (EN.Certificate.SharedKeys.v11436, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (16229) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01321, maskMove0), (EN.Certificate.SharedKeys.v04225, maskMove95), (EN.Certificate.SharedKeys.v04332, maskMove82), (EN.Certificate.SharedKeys.v06223, maskMove96), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v06267, maskMove90), (EN.Certificate.SharedKeys.v06719, maskMove86), (EN.Certificate.SharedKeys.v09101, maskMove92), (EN.Certificate.SharedKeys.v09232, maskMove88), (EN.Certificate.SharedKeys.v07571, maskMove3), (EN.Certificate.SharedKeys.v07756, maskMove4), (EN.Certificate.SharedKeys.v10282, maskMove7), (EN.Certificate.SharedKeys.v10490, maskMove8), (EN.Certificate.SharedKeys.v10316, maskMove94), (EN.Certificate.SharedKeys.v10540, maskMove12), (EN.Certificate.SharedKeys.v11211, maskMove15), (EN.Certificate.SharedKeys.v11436, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (3593045) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01317, maskMove0), (EN.Certificate.SharedKeys.v05004, maskMove97), (EN.Certificate.SharedKeys.v05514, maskMove83), (EN.Certificate.SharedKeys.v06223, maskMove96), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v07436, maskMove91), (EN.Certificate.SharedKeys.v08361, maskMove87), (EN.Certificate.SharedKeys.v09101, maskMove92), (EN.Certificate.SharedKeys.v09232, maskMove88), (EN.Certificate.SharedKeys.v09748, maskMove5), (EN.Certificate.SharedKeys.v09871, maskMove6), (EN.Certificate.SharedKeys.v10282, maskMove7), (EN.Certificate.SharedKeys.v10490, maskMove8), (EN.Certificate.SharedKeys.v10941, maskMove13), (EN.Certificate.SharedKeys.v11010, maskMove14), (EN.Certificate.SharedKeys.v11211, maskMove15), (EN.Certificate.SharedKeys.v11436, maskMove16)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-10657629) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01313, maskMove0), (EN.Certificate.SharedKeys.v07018, maskMove1), (EN.Certificate.SharedKeys.v07227, maskMove2), (EN.Certificate.SharedKeys.v07571, maskMove3), (EN.Certificate.SharedKeys.v07756, maskMove4), (EN.Certificate.SharedKeys.v09748, maskMove5), (EN.Certificate.SharedKeys.v09871, maskMove6), (EN.Certificate.SharedKeys.v10282, maskMove7), (EN.Certificate.SharedKeys.v10490, maskMove8), (EN.Certificate.SharedKeys.v09767, maskMove93), (EN.Certificate.SharedKeys.v09914, maskMove10), (EN.Certificate.SharedKeys.v10316, maskMove94), (EN.Certificate.SharedKeys.v10540, maskMove12), (EN.Certificate.SharedKeys.v10941, maskMove13), (EN.Certificate.SharedKeys.v11010, maskMove14), (EN.Certificate.SharedKeys.v11211, maskMove15), (EN.Certificate.SharedKeys.v11436, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (52533) 8388608, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05025, maskMove17), (EN.Certificate.SharedKeys.v16267, maskMove18), (EN.Certificate.SharedKeys.v16919, maskMove19), (EN.Certificate.SharedKeys.v17064, maskMove20), (EN.Certificate.SharedKeys.v18485, maskMove21), (EN.Certificate.SharedKeys.v18029, maskMove22), (EN.Certificate.SharedKeys.v18499, maskMove23), (EN.Certificate.SharedKeys.v21936, maskMove24), (EN.Certificate.SharedKeys.v22563, maskMove25), (EN.Certificate.SharedKeys.v18284, maskMove26), (EN.Certificate.SharedKeys.v22244, maskMove27), (EN.Certificate.SharedKeys.v19208, maskMove28), (EN.Certificate.SharedKeys.v22820, maskMove29), (EN.Certificate.SharedKeys.v25649, maskMove30), (EN.Certificate.SharedKeys.v25803, maskMove31), (EN.Certificate.SharedKeys.v26126, maskMove32), (EN.Certificate.SharedKeys.v26674, maskMove33), (EN.Certificate.SharedKeys.v22099, maskMove34), (EN.Certificate.SharedKeys.v22259, maskMove35), (EN.Certificate.SharedKeys.v24774, maskMove36), (EN.Certificate.SharedKeys.v25824, maskMove37), (EN.Certificate.SharedKeys.v22737, maskMove38), (EN.Certificate.SharedKeys.v22834, maskMove39), (EN.Certificate.SharedKeys.v26647, maskMove40), (EN.Certificate.SharedKeys.v26713, maskMove41), (EN.Certificate.SharedKeys.v27483, maskMove42), (EN.Certificate.SharedKeys.v27749, maskMove43), (EN.Certificate.SharedKeys.v27798, maskMove44), (EN.Certificate.SharedKeys.v27920, maskMove45), (EN.Certificate.SharedKeys.v27863, maskMove46), (EN.Certificate.SharedKeys.v27929, maskMove47), (EN.Certificate.SharedKeys.v28017, maskMove48), (EN.Certificate.SharedKeys.v28066, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3870229) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05024, maskMove17), (EN.Certificate.SharedKeys.v16277, maskMove50), (EN.Certificate.SharedKeys.v16919, maskMove19), (EN.Certificate.SharedKeys.v18046, maskMove51), (EN.Certificate.SharedKeys.v18485, maskMove21), (EN.Certificate.SharedKeys.v17075, maskMove52), (EN.Certificate.SharedKeys.v18499, maskMove23), (EN.Certificate.SharedKeys.v21948, maskMove53), (EN.Certificate.SharedKeys.v22563, maskMove25), (EN.Certificate.SharedKeys.v22087, maskMove54), (EN.Certificate.SharedKeys.v22244, maskMove27), (EN.Certificate.SharedKeys.v22719, maskMove55), (EN.Certificate.SharedKeys.v22820, maskMove29), (EN.Certificate.SharedKeys.v24789, maskMove56), (EN.Certificate.SharedKeys.v25803, maskMove31), (EN.Certificate.SharedKeys.v26608, maskMove57), (EN.Certificate.SharedKeys.v26674, maskMove33), (EN.Certificate.SharedKeys.v18294, maskMove58), (EN.Certificate.SharedKeys.v22259, maskMove35), (EN.Certificate.SharedKeys.v25660, maskMove98), (EN.Certificate.SharedKeys.v25824, maskMove37), (EN.Certificate.SharedKeys.v19219, maskMove60), (EN.Certificate.SharedKeys.v22834, maskMove39), (EN.Certificate.SharedKeys.v26157, maskMove61), (EN.Certificate.SharedKeys.v26713, maskMove41), (EN.Certificate.SharedKeys.v27506, maskMove62), (EN.Certificate.SharedKeys.v27749, maskMove43), (EN.Certificate.SharedKeys.v27854, maskMove63), (EN.Certificate.SharedKeys.v27920, maskMove45), (EN.Certificate.SharedKeys.v27810, maskMove99), (EN.Certificate.SharedKeys.v27929, maskMove47), (EN.Certificate.SharedKeys.v28026, maskMove65), (EN.Certificate.SharedKeys.v28066, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-11817939) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05023, maskMove17), (EN.Certificate.SharedKeys.v16867, maskMove66), (EN.Certificate.SharedKeys.v17064, maskMove20), (EN.Certificate.SharedKeys.v18046, maskMove51), (EN.Certificate.SharedKeys.v18485, maskMove21), (EN.Certificate.SharedKeys.v21807, maskMove67), (EN.Certificate.SharedKeys.v21936, maskMove24), (EN.Certificate.SharedKeys.v21948, maskMove53), (EN.Certificate.SharedKeys.v22563, maskMove25), (EN.Certificate.SharedKeys.v19026, maskMove68), (EN.Certificate.SharedKeys.v19208, maskMove28), (EN.Certificate.SharedKeys.v22719, maskMove55), (EN.Certificate.SharedKeys.v22820, maskMove29), (EN.Certificate.SharedKeys.v26071, maskMove69), (EN.Certificate.SharedKeys.v26126, maskMove32), (EN.Certificate.SharedKeys.v26608, maskMove57), (EN.Certificate.SharedKeys.v26674, maskMove33), (EN.Certificate.SharedKeys.v24636, maskMove70), (EN.Certificate.SharedKeys.v24774, maskMove36), (EN.Certificate.SharedKeys.v25660, maskMove98), (EN.Certificate.SharedKeys.v25824, maskMove37), (EN.Certificate.SharedKeys.v26102, maskMove71), (EN.Certificate.SharedKeys.v26647, maskMove40), (EN.Certificate.SharedKeys.v26157, maskMove61), (EN.Certificate.SharedKeys.v26713, maskMove41), (EN.Certificate.SharedKeys.v27767, maskMove72), (EN.Certificate.SharedKeys.v27798, maskMove44), (EN.Certificate.SharedKeys.v27854, maskMove63), (EN.Certificate.SharedKeys.v27920, maskMove45), (EN.Certificate.SharedKeys.v27957, maskMove73), (EN.Certificate.SharedKeys.v28017, maskMove48), (EN.Certificate.SharedKeys.v28026, maskMove65), (EN.Certificate.SharedKeys.v28066, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-891927) 16777216, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05022, maskMove17), (EN.Certificate.SharedKeys.v16865, maskMove74), (EN.Certificate.SharedKeys.v18029, maskMove22), (EN.Certificate.SharedKeys.v17075, maskMove52), (EN.Certificate.SharedKeys.v18499, maskMove23), (EN.Certificate.SharedKeys.v21807, maskMove67), (EN.Certificate.SharedKeys.v21936, maskMove24), (EN.Certificate.SharedKeys.v21948, maskMove53), (EN.Certificate.SharedKeys.v22563, maskMove25), (EN.Certificate.SharedKeys.v24633, maskMove75), (EN.Certificate.SharedKeys.v25649, maskMove30), (EN.Certificate.SharedKeys.v24789, maskMove56), (EN.Certificate.SharedKeys.v25803, maskMove31), (EN.Certificate.SharedKeys.v26071, maskMove69), (EN.Certificate.SharedKeys.v26126, maskMove32), (EN.Certificate.SharedKeys.v26608, maskMove57), (EN.Certificate.SharedKeys.v26674, maskMove33), (EN.Certificate.SharedKeys.v19041, maskMove76), (EN.Certificate.SharedKeys.v22737, maskMove38), (EN.Certificate.SharedKeys.v19219, maskMove60), (EN.Certificate.SharedKeys.v22834, maskMove39), (EN.Certificate.SharedKeys.v26102, maskMove71), (EN.Certificate.SharedKeys.v26647, maskMove40), (EN.Certificate.SharedKeys.v26157, maskMove61), (EN.Certificate.SharedKeys.v26713, maskMove41), (EN.Certificate.SharedKeys.v27779, maskMove100), (EN.Certificate.SharedKeys.v27863, maskMove46), (EN.Certificate.SharedKeys.v27810, maskMove99), (EN.Certificate.SharedKeys.v27929, maskMove47), (EN.Certificate.SharedKeys.v27957, maskMove73), (EN.Certificate.SharedKeys.v28017, maskMove48), (EN.Certificate.SharedKeys.v28026, maskMove65), (EN.Certificate.SharedKeys.v28066, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04768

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
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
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
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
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
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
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
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1793983) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05021, maskMove0), (EN.Certificate.SharedKeys.v18063, maskMove1), (EN.Certificate.SharedKeys.v18284, maskMove2), (EN.Certificate.SharedKeys.v22087, maskMove3), (EN.Certificate.SharedKeys.v22244, maskMove4), (EN.Certificate.SharedKeys.v19026, maskMove5), (EN.Certificate.SharedKeys.v19208, maskMove6), (EN.Certificate.SharedKeys.v22719, maskMove7), (EN.Certificate.SharedKeys.v22820, maskMove8), (EN.Certificate.SharedKeys.v24633, maskMove9), (EN.Certificate.SharedKeys.v25649, maskMove10), (EN.Certificate.SharedKeys.v24789, maskMove11), (EN.Certificate.SharedKeys.v25803, maskMove12), (EN.Certificate.SharedKeys.v26071, maskMove13), (EN.Certificate.SharedKeys.v26126, maskMove14), (EN.Certificate.SharedKeys.v26608, maskMove15), (EN.Certificate.SharedKeys.v26674, maskMove16), (EN.Certificate.SharedKeys.v27450, maskMove17), (EN.Certificate.SharedKeys.v27483, maskMove18), (EN.Certificate.SharedKeys.v27506, maskMove19), (EN.Certificate.SharedKeys.v27749, maskMove20), (EN.Certificate.SharedKeys.v27767, maskMove21), (EN.Certificate.SharedKeys.v27798, maskMove22), (EN.Certificate.SharedKeys.v27854, maskMove23), (EN.Certificate.SharedKeys.v27920, maskMove24), (EN.Certificate.SharedKeys.v27779, maskMove25), (EN.Certificate.SharedKeys.v27863, maskMove26), (EN.Certificate.SharedKeys.v27810, maskMove27), (EN.Certificate.SharedKeys.v27929, maskMove28), (EN.Certificate.SharedKeys.v27957, maskMove29), (EN.Certificate.SharedKeys.v28017, maskMove30), (EN.Certificate.SharedKeys.v28026, maskMove31), (EN.Certificate.SharedKeys.v28066, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (266385) 67108864, #[(⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05020, maskMove0), (EN.Certificate.SharedKeys.v18075, maskMove33), (EN.Certificate.SharedKeys.v22099, maskMove34), (EN.Certificate.SharedKeys.v18294, maskMove35), (EN.Certificate.SharedKeys.v22259, maskMove36), (EN.Certificate.SharedKeys.v24636, maskMove37), (EN.Certificate.SharedKeys.v24774, maskMove38), (EN.Certificate.SharedKeys.v25660, maskMove39), (EN.Certificate.SharedKeys.v25824, maskMove40), (EN.Certificate.SharedKeys.v19041, maskMove41), (EN.Certificate.SharedKeys.v22737, maskMove42), (EN.Certificate.SharedKeys.v19219, maskMove43), (EN.Certificate.SharedKeys.v22834, maskMove44), (EN.Certificate.SharedKeys.v26102, maskMove45), (EN.Certificate.SharedKeys.v26647, maskMove46), (EN.Certificate.SharedKeys.v26157, maskMove47), (EN.Certificate.SharedKeys.v26713, maskMove48), (EN.Certificate.SharedKeys.v27450, maskMove17), (EN.Certificate.SharedKeys.v27483, maskMove18), (EN.Certificate.SharedKeys.v27506, maskMove19), (EN.Certificate.SharedKeys.v27749, maskMove20), (EN.Certificate.SharedKeys.v27767, maskMove21), (EN.Certificate.SharedKeys.v27798, maskMove22), (EN.Certificate.SharedKeys.v27854, maskMove23), (EN.Certificate.SharedKeys.v27920, maskMove24), (EN.Certificate.SharedKeys.v27779, maskMove25), (EN.Certificate.SharedKeys.v27863, maskMove26), (EN.Certificate.SharedKeys.v27810, maskMove27), (EN.Certificate.SharedKeys.v27929, maskMove28), (EN.Certificate.SharedKeys.v27957, maskMove29), (EN.Certificate.SharedKeys.v28017, maskMove30), (EN.Certificate.SharedKeys.v28026, maskMove31), (EN.Certificate.SharedKeys.v28066, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2666491) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00523, maskMove49), (EN.Certificate.SharedKeys.v01368, maskMove50), (EN.Certificate.SharedKeys.v01748, maskMove51), (EN.Certificate.SharedKeys.v02674, maskMove52), (EN.Certificate.SharedKeys.v03189, maskMove53), (EN.Certificate.SharedKeys.v02617, maskMove54), (EN.Certificate.SharedKeys.v03192, maskMove55), (EN.Certificate.SharedKeys.v03189, maskMove56), (EN.Certificate.SharedKeys.v03637, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2666491) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00523, maskMove49), (EN.Certificate.SharedKeys.v01368, maskMove50), (EN.Certificate.SharedKeys.v01748, maskMove51), (EN.Certificate.SharedKeys.v02674, maskMove52), (EN.Certificate.SharedKeys.v03189, maskMove53), (EN.Certificate.SharedKeys.v02617, maskMove54), (EN.Certificate.SharedKeys.v03192, maskMove55), (EN.Certificate.SharedKeys.v03189, maskMove56), (EN.Certificate.SharedKeys.v03637, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-488143) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, maskMove49), (EN.Certificate.SharedKeys.v01364, maskMove58), (EN.Certificate.SharedKeys.v01748, maskMove51), (EN.Certificate.SharedKeys.v02617, maskMove59), (EN.Certificate.SharedKeys.v03189, maskMove53), (EN.Certificate.SharedKeys.v02668, maskMove60), (EN.Certificate.SharedKeys.v03192, maskMove55), (EN.Certificate.SharedKeys.v03192, maskMove61), (EN.Certificate.SharedKeys.v03637, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-488143) 67108864, #[(⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 8, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00522, maskMove49), (EN.Certificate.SharedKeys.v01364, maskMove58), (EN.Certificate.SharedKeys.v01748, maskMove51), (EN.Certificate.SharedKeys.v02617, maskMove59), (EN.Certificate.SharedKeys.v03189, maskMove53), (EN.Certificate.SharedKeys.v02668, maskMove60), (EN.Certificate.SharedKeys.v03192, maskMove55), (EN.Certificate.SharedKeys.v03192, maskMove61), (EN.Certificate.SharedKeys.v03637, maskMove57)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-661897) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01356, maskMove58), (EN.Certificate.SharedKeys.v05029, maskMove62), (EN.Certificate.SharedKeys.v05565, maskMove63), (EN.Certificate.SharedKeys.v06274, maskMove64), (EN.Certificate.SharedKeys.v06726, maskMove65), (EN.Certificate.SharedKeys.v07430, maskMove66), (EN.Certificate.SharedKeys.v08389, maskMove67), (EN.Certificate.SharedKeys.v09120, maskMove68), (EN.Certificate.SharedKeys.v09267, maskMove69), (EN.Certificate.SharedKeys.v09784, maskMove70), (EN.Certificate.SharedKeys.v09935, maskMove71), (EN.Certificate.SharedKeys.v10343, maskMove72), (EN.Certificate.SharedKeys.v10568, maskMove73), (EN.Certificate.SharedKeys.v10954, maskMove74), (EN.Certificate.SharedKeys.v11042, maskMove75), (EN.Certificate.SharedKeys.v11225, maskMove76), (EN.Certificate.SharedKeys.v11450, maskMove77)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1061219) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01368, maskMove58), (EN.Certificate.SharedKeys.v04094, maskMove78), (EN.Certificate.SharedKeys.v04345, maskMove79), (EN.Certificate.SharedKeys.v05535, maskMove80), (EN.Certificate.SharedKeys.v06698, maskMove81), (EN.Certificate.SharedKeys.v05565, maskMove63), (EN.Certificate.SharedKeys.v06726, maskMove65), (EN.Certificate.SharedKeys.v08389, maskMove67), (EN.Certificate.SharedKeys.v09267, maskMove69), (EN.Certificate.SharedKeys.v07264, maskMove82), (EN.Certificate.SharedKeys.v07809, maskMove83), (EN.Certificate.SharedKeys.v09899, maskMove84), (EN.Certificate.SharedKeys.v10525, maskMove85), (EN.Certificate.SharedKeys.v09935, maskMove71), (EN.Certificate.SharedKeys.v10568, maskMove73), (EN.Certificate.SharedKeys.v11042, maskMove75), (EN.Certificate.SharedKeys.v11450, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (2093769) 33554432, #[(⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01359, maskMove58), (EN.Certificate.SharedKeys.v05010, maskMove86), (EN.Certificate.SharedKeys.v05535, maskMove80), (EN.Certificate.SharedKeys.v06244, maskMove87), (EN.Certificate.SharedKeys.v06698, maskMove81), (EN.Certificate.SharedKeys.v07430, maskMove66), (EN.Certificate.SharedKeys.v08389, maskMove67), (EN.Certificate.SharedKeys.v09120, maskMove68), (EN.Certificate.SharedKeys.v09267, maskMove69), (EN.Certificate.SharedKeys.v09755, maskMove88), (EN.Certificate.SharedKeys.v09899, maskMove84), (EN.Certificate.SharedKeys.v10301, maskMove89), (EN.Certificate.SharedKeys.v10525, maskMove85), (EN.Certificate.SharedKeys.v10954, maskMove74), (EN.Certificate.SharedKeys.v11042, maskMove75), (EN.Certificate.SharedKeys.v11225, maskMove76), (EN.Certificate.SharedKeys.v11450, maskMove77)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-715285) 8388608, #[(⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01363, maskMove58), (EN.Certificate.SharedKeys.v04236, maskMove90), (EN.Certificate.SharedKeys.v04345, maskMove79), (EN.Certificate.SharedKeys.v06244, maskMove87), (EN.Certificate.SharedKeys.v06698, maskMove81), (EN.Certificate.SharedKeys.v06274, maskMove64), (EN.Certificate.SharedKeys.v06726, maskMove65), (EN.Certificate.SharedKeys.v09120, maskMove68), (EN.Certificate.SharedKeys.v09267, maskMove69), (EN.Certificate.SharedKeys.v07613, maskMove91), (EN.Certificate.SharedKeys.v07809, maskMove83), (EN.Certificate.SharedKeys.v10301, maskMove89), (EN.Certificate.SharedKeys.v10525, maskMove85), (EN.Certificate.SharedKeys.v10343, maskMove72), (EN.Certificate.SharedKeys.v10568, maskMove73), (EN.Certificate.SharedKeys.v11225, maskMove76), (EN.Certificate.SharedKeys.v11450, maskMove77)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4597743) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01355, maskMove58), (EN.Certificate.SharedKeys.v07058, maskMove92), (EN.Certificate.SharedKeys.v07264, maskMove82), (EN.Certificate.SharedKeys.v07613, maskMove91), (EN.Certificate.SharedKeys.v07809, maskMove83), (EN.Certificate.SharedKeys.v09755, maskMove88), (EN.Certificate.SharedKeys.v09899, maskMove84), (EN.Certificate.SharedKeys.v10301, maskMove89), (EN.Certificate.SharedKeys.v10525, maskMove85), (EN.Certificate.SharedKeys.v09784, maskMove70), (EN.Certificate.SharedKeys.v09935, maskMove71), (EN.Certificate.SharedKeys.v10343, maskMove72), (EN.Certificate.SharedKeys.v10568, maskMove73), (EN.Certificate.SharedKeys.v10954, maskMove74), (EN.Certificate.SharedKeys.v11042, maskMove75), (EN.Certificate.SharedKeys.v11225, maskMove76), (EN.Certificate.SharedKeys.v11450, maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-257461) 4194304, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05029, maskMove93), (EN.Certificate.SharedKeys.v16268, maskMove94), (EN.Certificate.SharedKeys.v16920, maskMove95), (EN.Certificate.SharedKeys.v17065, maskMove96), (EN.Certificate.SharedKeys.v18486, maskMove97), (EN.Certificate.SharedKeys.v18030, maskMove98), (EN.Certificate.SharedKeys.v18486, maskMove99), (EN.Certificate.SharedKeys.v21937, maskMove100), (EN.Certificate.SharedKeys.v22564, maskMove101), (EN.Certificate.SharedKeys.v18287, maskMove2), (EN.Certificate.SharedKeys.v22245, maskMove4), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v25651, maskMove10), (EN.Certificate.SharedKeys.v25805, maskMove12), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v22088, maskMove34), (EN.Certificate.SharedKeys.v22245, maskMove36), (EN.Certificate.SharedKeys.v24781, maskMove38), (EN.Certificate.SharedKeys.v25805, maskMove40), (EN.Certificate.SharedKeys.v22720, maskMove42), (EN.Certificate.SharedKeys.v22821, maskMove44), (EN.Certificate.SharedKeys.v26613, maskMove46), (EN.Certificate.SharedKeys.v26679, maskMove48), (EN.Certificate.SharedKeys.v27486, maskMove18), (EN.Certificate.SharedKeys.v27750, maskMove20), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27855, maskMove26), (EN.Certificate.SharedKeys.v27921, maskMove28), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-257461) 4194304, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05029, maskMove93), (EN.Certificate.SharedKeys.v16268, maskMove94), (EN.Certificate.SharedKeys.v16920, maskMove95), (EN.Certificate.SharedKeys.v17065, maskMove96), (EN.Certificate.SharedKeys.v18486, maskMove97), (EN.Certificate.SharedKeys.v18030, maskMove98), (EN.Certificate.SharedKeys.v18486, maskMove99), (EN.Certificate.SharedKeys.v21937, maskMove100), (EN.Certificate.SharedKeys.v22564, maskMove101), (EN.Certificate.SharedKeys.v18287, maskMove2), (EN.Certificate.SharedKeys.v22245, maskMove4), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v25651, maskMove10), (EN.Certificate.SharedKeys.v25805, maskMove12), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v22088, maskMove34), (EN.Certificate.SharedKeys.v22245, maskMove36), (EN.Certificate.SharedKeys.v24781, maskMove38), (EN.Certificate.SharedKeys.v25805, maskMove40), (EN.Certificate.SharedKeys.v22720, maskMove42), (EN.Certificate.SharedKeys.v22821, maskMove44), (EN.Certificate.SharedKeys.v26613, maskMove46), (EN.Certificate.SharedKeys.v26679, maskMove48), (EN.Certificate.SharedKeys.v27486, maskMove18), (EN.Certificate.SharedKeys.v27750, maskMove20), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27855, maskMove26), (EN.Certificate.SharedKeys.v27921, maskMove28), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1209921) 16777216, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05028, maskMove93), (EN.Certificate.SharedKeys.v16863, maskMove102), (EN.Certificate.SharedKeys.v17065, maskMove96), (EN.Certificate.SharedKeys.v18030, maskMove103), (EN.Certificate.SharedKeys.v18486, maskMove97), (EN.Certificate.SharedKeys.v21808, maskMove104), (EN.Certificate.SharedKeys.v21937, maskMove100), (EN.Certificate.SharedKeys.v21937, maskMove105), (EN.Certificate.SharedKeys.v22564, maskMove101), (EN.Certificate.SharedKeys.v19027, maskMove5), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22720, maskMove7), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v26075, maskMove13), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26613, maskMove15), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v24632, maskMove106), (EN.Certificate.SharedKeys.v24781, maskMove38), (EN.Certificate.SharedKeys.v25651, maskMove39), (EN.Certificate.SharedKeys.v25805, maskMove40), (EN.Certificate.SharedKeys.v26075, maskMove45), (EN.Certificate.SharedKeys.v26613, maskMove46), (EN.Certificate.SharedKeys.v26130, maskMove47), (EN.Certificate.SharedKeys.v26679, maskMove48), (EN.Certificate.SharedKeys.v27770, maskMove21), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27855, maskMove23), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27958, maskMove29), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28018, maskMove31), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1209921) 16777216, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05028, maskMove93), (EN.Certificate.SharedKeys.v16863, maskMove102), (EN.Certificate.SharedKeys.v17065, maskMove96), (EN.Certificate.SharedKeys.v18030, maskMove103), (EN.Certificate.SharedKeys.v18486, maskMove97), (EN.Certificate.SharedKeys.v21808, maskMove104), (EN.Certificate.SharedKeys.v21937, maskMove100), (EN.Certificate.SharedKeys.v21937, maskMove105), (EN.Certificate.SharedKeys.v22564, maskMove101), (EN.Certificate.SharedKeys.v19027, maskMove5), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22720, maskMove7), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v26075, maskMove13), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26613, maskMove15), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v24632, maskMove106), (EN.Certificate.SharedKeys.v24781, maskMove38), (EN.Certificate.SharedKeys.v25651, maskMove39), (EN.Certificate.SharedKeys.v25805, maskMove40), (EN.Certificate.SharedKeys.v26075, maskMove45), (EN.Certificate.SharedKeys.v26613, maskMove46), (EN.Certificate.SharedKeys.v26130, maskMove47), (EN.Certificate.SharedKeys.v26679, maskMove48), (EN.Certificate.SharedKeys.v27770, maskMove21), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27855, maskMove23), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27958, maskMove29), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28018, maskMove31), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1425341) 16777216, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05027, maskMove93), (EN.Certificate.SharedKeys.v18066, maskMove1), (EN.Certificate.SharedKeys.v18287, maskMove2), (EN.Certificate.SharedKeys.v22088, maskMove3), (EN.Certificate.SharedKeys.v22245, maskMove4), (EN.Certificate.SharedKeys.v19027, maskMove5), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22720, maskMove7), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v24632, maskMove9), (EN.Certificate.SharedKeys.v25651, maskMove10), (EN.Certificate.SharedKeys.v24781, maskMove11), (EN.Certificate.SharedKeys.v25805, maskMove12), (EN.Certificate.SharedKeys.v26075, maskMove13), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26613, maskMove15), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v27453, maskMove17), (EN.Certificate.SharedKeys.v27486, maskMove18), (EN.Certificate.SharedKeys.v27486, maskMove19), (EN.Certificate.SharedKeys.v27750, maskMove20), (EN.Certificate.SharedKeys.v27770, maskMove21), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27855, maskMove23), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27770, maskMove107), (EN.Certificate.SharedKeys.v27855, maskMove26), (EN.Certificate.SharedKeys.v27801, maskMove108), (EN.Certificate.SharedKeys.v27921, maskMove28), (EN.Certificate.SharedKeys.v27958, maskMove29), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28018, maskMove31), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04784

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
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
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
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 566
  destination := 62
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 822
  destination := 126
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 310
  destination := 62
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1425341) 16777216, #[(⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05027, maskMove0), (EN.Certificate.SharedKeys.v18066, maskMove1), (EN.Certificate.SharedKeys.v18287, maskMove2), (EN.Certificate.SharedKeys.v22088, maskMove3), (EN.Certificate.SharedKeys.v22245, maskMove4), (EN.Certificate.SharedKeys.v19027, maskMove5), (EN.Certificate.SharedKeys.v19209, maskMove6), (EN.Certificate.SharedKeys.v22720, maskMove7), (EN.Certificate.SharedKeys.v22821, maskMove8), (EN.Certificate.SharedKeys.v24632, maskMove9), (EN.Certificate.SharedKeys.v25651, maskMove10), (EN.Certificate.SharedKeys.v24781, maskMove11), (EN.Certificate.SharedKeys.v25805, maskMove12), (EN.Certificate.SharedKeys.v26075, maskMove13), (EN.Certificate.SharedKeys.v26130, maskMove14), (EN.Certificate.SharedKeys.v26613, maskMove15), (EN.Certificate.SharedKeys.v26679, maskMove16), (EN.Certificate.SharedKeys.v27453, maskMove17), (EN.Certificate.SharedKeys.v27486, maskMove18), (EN.Certificate.SharedKeys.v27486, maskMove19), (EN.Certificate.SharedKeys.v27750, maskMove20), (EN.Certificate.SharedKeys.v27770, maskMove21), (EN.Certificate.SharedKeys.v27801, maskMove22), (EN.Certificate.SharedKeys.v27855, maskMove23), (EN.Certificate.SharedKeys.v27921, maskMove24), (EN.Certificate.SharedKeys.v27770, maskMove25), (EN.Certificate.SharedKeys.v27855, maskMove26), (EN.Certificate.SharedKeys.v27801, maskMove27), (EN.Certificate.SharedKeys.v27921, maskMove28), (EN.Certificate.SharedKeys.v27958, maskMove29), (EN.Certificate.SharedKeys.v28018, maskMove30), (EN.Certificate.SharedKeys.v28018, maskMove31), (EN.Certificate.SharedKeys.v28067, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (3624627) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01397, maskMove33), (EN.Certificate.SharedKeys.v05036, maskMove34), (EN.Certificate.SharedKeys.v05628, maskMove35), (EN.Certificate.SharedKeys.v06309, maskMove36), (EN.Certificate.SharedKeys.v06751, maskMove37), (EN.Certificate.SharedKeys.v07468, maskMove38), (EN.Certificate.SharedKeys.v08436, maskMove39), (EN.Certificate.SharedKeys.v09138, maskMove40), (EN.Certificate.SharedKeys.v09294, maskMove41), (EN.Certificate.SharedKeys.v09773, maskMove42), (EN.Certificate.SharedKeys.v09970, maskMove43), (EN.Certificate.SharedKeys.v10329, maskMove44), (EN.Certificate.SharedKeys.v10610, maskMove45), (EN.Certificate.SharedKeys.v10970, maskMove46), (EN.Certificate.SharedKeys.v11061, maskMove47), (EN.Certificate.SharedKeys.v11239, maskMove48), (EN.Certificate.SharedKeys.v11464, maskMove49)]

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
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-218591) 33554432, #[(⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01406, maskMove33), (EN.Certificate.SharedKeys.v04113, maskMove50), (EN.Certificate.SharedKeys.v04357, maskMove51), (EN.Certificate.SharedKeys.v05628, maskMove35), (EN.Certificate.SharedKeys.v06751, maskMove37), (EN.Certificate.SharedKeys.v05640, maskMove52), (EN.Certificate.SharedKeys.v06756, maskMove53), (EN.Certificate.SharedKeys.v08436, maskMove39), (EN.Certificate.SharedKeys.v09294, maskMove41), (EN.Certificate.SharedKeys.v07235, maskMove54), (EN.Certificate.SharedKeys.v07770, maskMove55), (EN.Certificate.SharedKeys.v09970, maskMove43), (EN.Certificate.SharedKeys.v10610, maskMove45), (EN.Certificate.SharedKeys.v09976, maskMove56), (EN.Certificate.SharedKeys.v10616, maskMove57), (EN.Certificate.SharedKeys.v11061, maskMove47), (EN.Certificate.SharedKeys.v11464, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (6912497) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01396, maskMove33), (EN.Certificate.SharedKeys.v05058, maskMove58), (EN.Certificate.SharedKeys.v05640, maskMove52), (EN.Certificate.SharedKeys.v06321, maskMove59), (EN.Certificate.SharedKeys.v06756, maskMove53), (EN.Certificate.SharedKeys.v07468, maskMove38), (EN.Certificate.SharedKeys.v08436, maskMove39), (EN.Certificate.SharedKeys.v09138, maskMove40), (EN.Certificate.SharedKeys.v09294, maskMove41), (EN.Certificate.SharedKeys.v09775, maskMove60), (EN.Certificate.SharedKeys.v09976, maskMove56), (EN.Certificate.SharedKeys.v10334, maskMove61), (EN.Certificate.SharedKeys.v10616, maskMove57), (EN.Certificate.SharedKeys.v10970, maskMove46), (EN.Certificate.SharedKeys.v11061, maskMove47), (EN.Certificate.SharedKeys.v11239, maskMove48), (EN.Certificate.SharedKeys.v11464, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1756787) 33554432, #[(⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01401, maskMove33), (EN.Certificate.SharedKeys.v04242, maskMove62), (EN.Certificate.SharedKeys.v04357, maskMove51), (EN.Certificate.SharedKeys.v06309, maskMove36), (EN.Certificate.SharedKeys.v06751, maskMove37), (EN.Certificate.SharedKeys.v06321, maskMove59), (EN.Certificate.SharedKeys.v06756, maskMove53), (EN.Certificate.SharedKeys.v09138, maskMove40), (EN.Certificate.SharedKeys.v09294, maskMove41), (EN.Certificate.SharedKeys.v07583, maskMove63), (EN.Certificate.SharedKeys.v07770, maskMove55), (EN.Certificate.SharedKeys.v10329, maskMove44), (EN.Certificate.SharedKeys.v10610, maskMove45), (EN.Certificate.SharedKeys.v10334, maskMove61), (EN.Certificate.SharedKeys.v10616, maskMove57), (EN.Certificate.SharedKeys.v11239, maskMove48), (EN.Certificate.SharedKeys.v11464, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (4363801) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01395, maskMove33), (EN.Certificate.SharedKeys.v07026, maskMove64), (EN.Certificate.SharedKeys.v07235, maskMove54), (EN.Certificate.SharedKeys.v07583, maskMove63), (EN.Certificate.SharedKeys.v07770, maskMove55), (EN.Certificate.SharedKeys.v09773, maskMove42), (EN.Certificate.SharedKeys.v09970, maskMove43), (EN.Certificate.SharedKeys.v10329, maskMove44), (EN.Certificate.SharedKeys.v10610, maskMove45), (EN.Certificate.SharedKeys.v09775, maskMove60), (EN.Certificate.SharedKeys.v09976, maskMove56), (EN.Certificate.SharedKeys.v10334, maskMove61), (EN.Certificate.SharedKeys.v10616, maskMove57), (EN.Certificate.SharedKeys.v10970, maskMove46), (EN.Certificate.SharedKeys.v11061, maskMove47), (EN.Certificate.SharedKeys.v11239, maskMove48), (EN.Certificate.SharedKeys.v11464, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-230723) 33554432, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05036, maskMove65), (EN.Certificate.SharedKeys.v16269, maskMove66), (EN.Certificate.SharedKeys.v16922, maskMove67), (EN.Certificate.SharedKeys.v17068, maskMove68), (EN.Certificate.SharedKeys.v18488, maskMove69), (EN.Certificate.SharedKeys.v18031, maskMove70), (EN.Certificate.SharedKeys.v18492, maskMove71), (EN.Certificate.SharedKeys.v21938, maskMove72), (EN.Certificate.SharedKeys.v22565, maskMove73), (EN.Certificate.SharedKeys.v18285, maskMove2), (EN.Certificate.SharedKeys.v22248, maskMove4), (EN.Certificate.SharedKeys.v19211, maskMove6), (EN.Certificate.SharedKeys.v22824, maskMove8), (EN.Certificate.SharedKeys.v25650, maskMove10), (EN.Certificate.SharedKeys.v25806, maskMove12), (EN.Certificate.SharedKeys.v26132, maskMove14), (EN.Certificate.SharedKeys.v26680, maskMove16), (EN.Certificate.SharedKeys.v22093, maskMove74), (EN.Certificate.SharedKeys.v22251, maskMove75), (EN.Certificate.SharedKeys.v24784, maskMove76), (EN.Certificate.SharedKeys.v25812, maskMove77), (EN.Certificate.SharedKeys.v22727, maskMove78), (EN.Certificate.SharedKeys.v22826, maskMove79), (EN.Certificate.SharedKeys.v26621, maskMove80), (EN.Certificate.SharedKeys.v26687, maskMove81), (EN.Certificate.SharedKeys.v27488, maskMove18), (EN.Certificate.SharedKeys.v27751, maskMove20), (EN.Certificate.SharedKeys.v27803, maskMove22), (EN.Certificate.SharedKeys.v27922, maskMove24), (EN.Certificate.SharedKeys.v27859, maskMove26), (EN.Certificate.SharedKeys.v27925, maskMove28), (EN.Certificate.SharedKeys.v28019, maskMove30), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-7922469) 67108864, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05035, maskMove65), (EN.Certificate.SharedKeys.v16273, maskMove82), (EN.Certificate.SharedKeys.v16922, maskMove67), (EN.Certificate.SharedKeys.v18041, maskMove83), (EN.Certificate.SharedKeys.v18488, maskMove69), (EN.Certificate.SharedKeys.v17070, maskMove84), (EN.Certificate.SharedKeys.v18492, maskMove71), (EN.Certificate.SharedKeys.v21943, maskMove85), (EN.Certificate.SharedKeys.v22565, maskMove73), (EN.Certificate.SharedKeys.v22090, maskMove3), (EN.Certificate.SharedKeys.v22248, maskMove4), (EN.Certificate.SharedKeys.v22724, maskMove7), (EN.Certificate.SharedKeys.v22824, maskMove8), (EN.Certificate.SharedKeys.v24775, maskMove11), (EN.Certificate.SharedKeys.v25806, maskMove12), (EN.Certificate.SharedKeys.v26614, maskMove15), (EN.Certificate.SharedKeys.v26680, maskMove16), (EN.Certificate.SharedKeys.v18290, maskMove86), (EN.Certificate.SharedKeys.v22251, maskMove75), (EN.Certificate.SharedKeys.v25656, maskMove87), (EN.Certificate.SharedKeys.v25812, maskMove77), (EN.Certificate.SharedKeys.v19213, maskMove88), (EN.Certificate.SharedKeys.v22826, maskMove79), (EN.Certificate.SharedKeys.v26137, maskMove89), (EN.Certificate.SharedKeys.v26687, maskMove81), (EN.Certificate.SharedKeys.v27492, maskMove19), (EN.Certificate.SharedKeys.v27751, maskMove20), (EN.Certificate.SharedKeys.v27856, maskMove23), (EN.Certificate.SharedKeys.v27922, maskMove24), (EN.Certificate.SharedKeys.v27806, maskMove27), (EN.Certificate.SharedKeys.v27925, maskMove28), (EN.Certificate.SharedKeys.v28022, maskMove31), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5957555) 67108864, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05034, maskMove65), (EN.Certificate.SharedKeys.v16870, maskMove90), (EN.Certificate.SharedKeys.v17068, maskMove68), (EN.Certificate.SharedKeys.v18041, maskMove83), (EN.Certificate.SharedKeys.v18488, maskMove69), (EN.Certificate.SharedKeys.v21809, maskMove91), (EN.Certificate.SharedKeys.v21938, maskMove72), (EN.Certificate.SharedKeys.v21943, maskMove85), (EN.Certificate.SharedKeys.v22565, maskMove73), (EN.Certificate.SharedKeys.v19030, maskMove5), (EN.Certificate.SharedKeys.v19211, maskMove6), (EN.Certificate.SharedKeys.v22724, maskMove7), (EN.Certificate.SharedKeys.v22824, maskMove8), (EN.Certificate.SharedKeys.v26077, maskMove13), (EN.Certificate.SharedKeys.v26132, maskMove14), (EN.Certificate.SharedKeys.v26614, maskMove15), (EN.Certificate.SharedKeys.v26680, maskMove16), (EN.Certificate.SharedKeys.v24643, maskMove92), (EN.Certificate.SharedKeys.v24784, maskMove76), (EN.Certificate.SharedKeys.v25656, maskMove87), (EN.Certificate.SharedKeys.v25812, maskMove77), (EN.Certificate.SharedKeys.v26082, maskMove93), (EN.Certificate.SharedKeys.v26621, maskMove80), (EN.Certificate.SharedKeys.v26137, maskMove89), (EN.Certificate.SharedKeys.v26687, maskMove81), (EN.Certificate.SharedKeys.v27772, maskMove21), (EN.Certificate.SharedKeys.v27803, maskMove22), (EN.Certificate.SharedKeys.v27856, maskMove23), (EN.Certificate.SharedKeys.v27922, maskMove24), (EN.Certificate.SharedKeys.v27959, maskMove29), (EN.Certificate.SharedKeys.v28019, maskMove30), (EN.Certificate.SharedKeys.v28022, maskMove31), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-301611) 2097152, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05033, maskMove65), (EN.Certificate.SharedKeys.v16864, maskMove94), (EN.Certificate.SharedKeys.v18031, maskMove70), (EN.Certificate.SharedKeys.v17070, maskMove84), (EN.Certificate.SharedKeys.v18492, maskMove71), (EN.Certificate.SharedKeys.v21809, maskMove91), (EN.Certificate.SharedKeys.v21938, maskMove72), (EN.Certificate.SharedKeys.v21943, maskMove85), (EN.Certificate.SharedKeys.v22565, maskMove73), (EN.Certificate.SharedKeys.v24631, maskMove9), (EN.Certificate.SharedKeys.v25650, maskMove10), (EN.Certificate.SharedKeys.v24775, maskMove11), (EN.Certificate.SharedKeys.v25806, maskMove12), (EN.Certificate.SharedKeys.v26077, maskMove13), (EN.Certificate.SharedKeys.v26132, maskMove14), (EN.Certificate.SharedKeys.v26614, maskMove15), (EN.Certificate.SharedKeys.v26680, maskMove16), (EN.Certificate.SharedKeys.v19033, maskMove95), (EN.Certificate.SharedKeys.v22727, maskMove78), (EN.Certificate.SharedKeys.v19213, maskMove88), (EN.Certificate.SharedKeys.v22826, maskMove79), (EN.Certificate.SharedKeys.v26082, maskMove93), (EN.Certificate.SharedKeys.v26621, maskMove80), (EN.Certificate.SharedKeys.v26137, maskMove89), (EN.Certificate.SharedKeys.v26687, maskMove81), (EN.Certificate.SharedKeys.v27775, maskMove25), (EN.Certificate.SharedKeys.v27859, maskMove26), (EN.Certificate.SharedKeys.v27806, maskMove27), (EN.Certificate.SharedKeys.v27925, maskMove28), (EN.Certificate.SharedKeys.v27959, maskMove29), (EN.Certificate.SharedKeys.v28019, maskMove30), (EN.Certificate.SharedKeys.v28022, maskMove31), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-492087) 67108864, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05032, maskMove65), (EN.Certificate.SharedKeys.v18064, maskMove1), (EN.Certificate.SharedKeys.v18285, maskMove2), (EN.Certificate.SharedKeys.v22090, maskMove3), (EN.Certificate.SharedKeys.v22248, maskMove4), (EN.Certificate.SharedKeys.v19030, maskMove5), (EN.Certificate.SharedKeys.v19211, maskMove6), (EN.Certificate.SharedKeys.v22724, maskMove7), (EN.Certificate.SharedKeys.v22824, maskMove8), (EN.Certificate.SharedKeys.v24631, maskMove9), (EN.Certificate.SharedKeys.v25650, maskMove10), (EN.Certificate.SharedKeys.v24775, maskMove11), (EN.Certificate.SharedKeys.v25806, maskMove12), (EN.Certificate.SharedKeys.v26077, maskMove13), (EN.Certificate.SharedKeys.v26132, maskMove14), (EN.Certificate.SharedKeys.v26614, maskMove15), (EN.Certificate.SharedKeys.v26680, maskMove16), (EN.Certificate.SharedKeys.v27455, maskMove17), (EN.Certificate.SharedKeys.v27488, maskMove18), (EN.Certificate.SharedKeys.v27492, maskMove19), (EN.Certificate.SharedKeys.v27751, maskMove20), (EN.Certificate.SharedKeys.v27772, maskMove21), (EN.Certificate.SharedKeys.v27803, maskMove22), (EN.Certificate.SharedKeys.v27856, maskMove23), (EN.Certificate.SharedKeys.v27922, maskMove24), (EN.Certificate.SharedKeys.v27775, maskMove25), (EN.Certificate.SharedKeys.v27859, maskMove26), (EN.Certificate.SharedKeys.v27806, maskMove27), (EN.Certificate.SharedKeys.v27925, maskMove28), (EN.Certificate.SharedKeys.v27959, maskMove29), (EN.Certificate.SharedKeys.v28019, maskMove30), (EN.Certificate.SharedKeys.v28022, maskMove31), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (61567) 67108864, #[(⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05031, maskMove65), (EN.Certificate.SharedKeys.v18071, maskMove96), (EN.Certificate.SharedKeys.v22093, maskMove74), (EN.Certificate.SharedKeys.v18290, maskMove86), (EN.Certificate.SharedKeys.v22251, maskMove75), (EN.Certificate.SharedKeys.v24643, maskMove92), (EN.Certificate.SharedKeys.v24784, maskMove76), (EN.Certificate.SharedKeys.v25656, maskMove87), (EN.Certificate.SharedKeys.v25812, maskMove77), (EN.Certificate.SharedKeys.v19033, maskMove95), (EN.Certificate.SharedKeys.v22727, maskMove78), (EN.Certificate.SharedKeys.v19213, maskMove88), (EN.Certificate.SharedKeys.v22826, maskMove79), (EN.Certificate.SharedKeys.v26082, maskMove93), (EN.Certificate.SharedKeys.v26621, maskMove80), (EN.Certificate.SharedKeys.v26137, maskMove89), (EN.Certificate.SharedKeys.v26687, maskMove81), (EN.Certificate.SharedKeys.v27455, maskMove17), (EN.Certificate.SharedKeys.v27488, maskMove18), (EN.Certificate.SharedKeys.v27492, maskMove19), (EN.Certificate.SharedKeys.v27751, maskMove20), (EN.Certificate.SharedKeys.v27772, maskMove21), (EN.Certificate.SharedKeys.v27803, maskMove22), (EN.Certificate.SharedKeys.v27856, maskMove23), (EN.Certificate.SharedKeys.v27922, maskMove24), (EN.Certificate.SharedKeys.v27775, maskMove25), (EN.Certificate.SharedKeys.v27859, maskMove26), (EN.Certificate.SharedKeys.v27806, maskMove27), (EN.Certificate.SharedKeys.v27925, maskMove28), (EN.Certificate.SharedKeys.v27959, maskMove29), (EN.Certificate.SharedKeys.v28019, maskMove30), (EN.Certificate.SharedKeys.v28022, maskMove31), (EN.Certificate.SharedKeys.v28068, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-458191) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00497, maskMove97), (EN.Certificate.SharedKeys.v01347, maskMove98), (EN.Certificate.SharedKeys.v02578, maskMove99), (EN.Certificate.SharedKeys.v02715, maskMove100), (EN.Certificate.SharedKeys.v03139, maskMove101), (EN.Certificate.SharedKeys.v01734, maskMove102), (EN.Certificate.SharedKeys.v03158, maskMove103), (EN.Certificate.SharedKeys.v03243, maskMove104), (EN.Certificate.SharedKeys.v03621, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-585527) 16777216, #[(⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00500, maskMove97), (EN.Certificate.SharedKeys.v01443, maskMove106), (EN.Certificate.SharedKeys.v01719, maskMove107), (EN.Certificate.SharedKeys.v02709, maskMove108), (EN.Certificate.SharedKeys.v03137, maskMove109), (EN.Certificate.SharedKeys.v02715, maskMove100), (EN.Certificate.SharedKeys.v03139, maskMove101), (EN.Certificate.SharedKeys.v03243, maskMove104), (EN.Certificate.SharedKeys.v03621, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2212567) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00498, maskMove97), (EN.Certificate.SharedKeys.v01342, maskMove110), (EN.Certificate.SharedKeys.v02573, maskMove111), (EN.Certificate.SharedKeys.v02709, maskMove108), (EN.Certificate.SharedKeys.v03137, maskMove109), (EN.Certificate.SharedKeys.v01734, maskMove102), (EN.Certificate.SharedKeys.v03158, maskMove103), (EN.Certificate.SharedKeys.v03243, maskMove104), (EN.Certificate.SharedKeys.v03621, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4853495) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00507, maskMove97), (EN.Certificate.SharedKeys.v01302, maskMove33), (EN.Certificate.SharedKeys.v01719, maskMove107), (EN.Certificate.SharedKeys.v02573, maskMove111), (EN.Certificate.SharedKeys.v03137, maskMove109), (EN.Certificate.SharedKeys.v02578, maskMove99), (EN.Certificate.SharedKeys.v03139, maskMove101), (EN.Certificate.SharedKeys.v03158, maskMove103), (EN.Certificate.SharedKeys.v03621, maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04784
end
