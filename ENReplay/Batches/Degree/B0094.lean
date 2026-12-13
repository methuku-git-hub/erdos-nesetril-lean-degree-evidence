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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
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
public import EN.Certificate.ReplayIndexedTargets

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06016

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
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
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
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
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
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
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
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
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
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-898663) 67108864, #[(⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02652, maskMove0), (EN.Certificate.SharedKeys.v08256, maskMove1), (EN.Certificate.SharedKeys.v09816, maskMove2), (EN.Certificate.SharedKeys.v10001, maskMove3), (EN.Certificate.SharedKeys.v13072, maskMove4), (EN.Certificate.SharedKeys.v10369, maskMove5), (EN.Certificate.SharedKeys.v11091, maskMove6), (EN.Certificate.SharedKeys.v13530, maskMove7), (EN.Certificate.SharedKeys.v13904, maskMove8), (EN.Certificate.SharedKeys.v10297, maskMove9), (EN.Certificate.SharedKeys.v13503, maskMove10), (EN.Certificate.SharedKeys.v11222, maskMove11), (EN.Certificate.SharedKeys.v13998, maskMove12), (EN.Certificate.SharedKeys.v14661, maskMove13), (EN.Certificate.SharedKeys.v14790, maskMove14), (EN.Certificate.SharedKeys.v14867, maskMove15), (EN.Certificate.SharedKeys.v15080, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (110685) 8388608, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05657, maskMove17), (EN.Certificate.SharedKeys.v16371, maskMove18), (EN.Certificate.SharedKeys.v17160, maskMove19), (EN.Certificate.SharedKeys.v17192, maskMove20), (EN.Certificate.SharedKeys.v18778, maskMove21), (EN.Certificate.SharedKeys.v18272, maskMove22), (EN.Certificate.SharedKeys.v19189, maskMove23), (EN.Certificate.SharedKeys.v22386, maskMove24), (EN.Certificate.SharedKeys.v23062, maskMove25), (EN.Certificate.SharedKeys.v18335, maskMove26), (EN.Certificate.SharedKeys.v22426, maskMove27), (EN.Certificate.SharedKeys.v19287, maskMove28), (EN.Certificate.SharedKeys.v23109, maskMove29), (EN.Certificate.SharedKeys.v25718, maskMove30), (EN.Certificate.SharedKeys.v26268, maskMove31), (EN.Certificate.SharedKeys.v26378, maskMove32), (EN.Certificate.SharedKeys.v27191, maskMove33), (EN.Certificate.SharedKeys.v24590, maskMove34), (EN.Certificate.SharedKeys.v24977, maskMove35), (EN.Certificate.SharedKeys.v25011, maskMove36), (EN.Certificate.SharedKeys.v27366, maskMove37), (EN.Certificate.SharedKeys.v27596, maskMove38), (EN.Certificate.SharedKeys.v27920, maskMove39), (EN.Certificate.SharedKeys.v28649, maskMove40), (EN.Certificate.SharedKeys.v29342, maskMove41), (EN.Certificate.SharedKeys.v27686, maskMove42), (EN.Certificate.SharedKeys.v28771, maskMove43), (EN.Certificate.SharedKeys.v28027, maskMove44), (EN.Certificate.SharedKeys.v29487, maskMove45), (EN.Certificate.SharedKeys.v29815, maskMove46), (EN.Certificate.SharedKeys.v29983, maskMove47), (EN.Certificate.SharedKeys.v30064, maskMove48), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-89641) 67108864, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05656, maskMove17), (EN.Certificate.SharedKeys.v16918, maskMove50), (EN.Certificate.SharedKeys.v17160, maskMove19), (EN.Certificate.SharedKeys.v18665, maskMove51), (EN.Certificate.SharedKeys.v18778, maskMove21), (EN.Certificate.SharedKeys.v19010, maskMove52), (EN.Certificate.SharedKeys.v19189, maskMove23), (EN.Certificate.SharedKeys.v22944, maskMove53), (EN.Certificate.SharedKeys.v23062, maskMove25), (EN.Certificate.SharedKeys.v22258, maskMove54), (EN.Certificate.SharedKeys.v22426, maskMove27), (EN.Certificate.SharedKeys.v22993, maskMove55), (EN.Certificate.SharedKeys.v23109, maskMove29), (EN.Certificate.SharedKeys.v26147, maskMove56), (EN.Certificate.SharedKeys.v26268, maskMove31), (EN.Certificate.SharedKeys.v27113, maskMove57), (EN.Certificate.SharedKeys.v27191, maskMove33), (EN.Certificate.SharedKeys.v24875, maskMove58), (EN.Certificate.SharedKeys.v24977, maskMove35), (EN.Certificate.SharedKeys.v27325, maskMove59), (EN.Certificate.SharedKeys.v27366, maskMove37), (EN.Certificate.SharedKeys.v27798, maskMove60), (EN.Certificate.SharedKeys.v27920, maskMove39), (EN.Certificate.SharedKeys.v29264, maskMove61), (EN.Certificate.SharedKeys.v29342, maskMove41), (EN.Certificate.SharedKeys.v28705, maskMove62), (EN.Certificate.SharedKeys.v28771, maskMove43), (EN.Certificate.SharedKeys.v29409, maskMove63), (EN.Certificate.SharedKeys.v29487, maskMove45), (EN.Certificate.SharedKeys.v29937, maskMove64), (EN.Certificate.SharedKeys.v29983, maskMove47), (EN.Certificate.SharedKeys.v30140, maskMove65), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (195131) 4194304, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05655, maskMove17), (EN.Certificate.SharedKeys.v16962, maskMove66), (EN.Certificate.SharedKeys.v17192, maskMove20), (EN.Certificate.SharedKeys.v18665, maskMove51), (EN.Certificate.SharedKeys.v18778, maskMove21), (EN.Certificate.SharedKeys.v22212, maskMove67), (EN.Certificate.SharedKeys.v22386, maskMove24), (EN.Certificate.SharedKeys.v22944, maskMove53), (EN.Certificate.SharedKeys.v23062, maskMove25), (EN.Certificate.SharedKeys.v19131, maskMove68), (EN.Certificate.SharedKeys.v19287, maskMove28), (EN.Certificate.SharedKeys.v22993, maskMove55), (EN.Certificate.SharedKeys.v23109, maskMove29), (EN.Certificate.SharedKeys.v26311, maskMove69), (EN.Certificate.SharedKeys.v26378, maskMove32), (EN.Certificate.SharedKeys.v27113, maskMove57), (EN.Certificate.SharedKeys.v27191, maskMove33), (EN.Certificate.SharedKeys.v24919, maskMove70), (EN.Certificate.SharedKeys.v25011, maskMove36), (EN.Certificate.SharedKeys.v27325, maskMove59), (EN.Certificate.SharedKeys.v27366, maskMove37), (EN.Certificate.SharedKeys.v28583, maskMove71), (EN.Certificate.SharedKeys.v28649, maskMove40), (EN.Certificate.SharedKeys.v29264, maskMove61), (EN.Certificate.SharedKeys.v29342, maskMove41), (EN.Certificate.SharedKeys.v27960, maskMove72), (EN.Certificate.SharedKeys.v28027, maskMove44), (EN.Certificate.SharedKeys.v29409, maskMove63), (EN.Certificate.SharedKeys.v29487, maskMove45), (EN.Certificate.SharedKeys.v30021, maskMove73), (EN.Certificate.SharedKeys.v30064, maskMove48), (EN.Certificate.SharedKeys.v30140, maskMove65), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2349643) 67108864, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05654, maskMove17), (EN.Certificate.SharedKeys.v18053, maskMove74), (EN.Certificate.SharedKeys.v18272, maskMove22), (EN.Certificate.SharedKeys.v19010, maskMove52), (EN.Certificate.SharedKeys.v19189, maskMove23), (EN.Certificate.SharedKeys.v22212, maskMove67), (EN.Certificate.SharedKeys.v22386, maskMove24), (EN.Certificate.SharedKeys.v22944, maskMove53), (EN.Certificate.SharedKeys.v23062, maskMove25), (EN.Certificate.SharedKeys.v25665, maskMove75), (EN.Certificate.SharedKeys.v25718, maskMove30), (EN.Certificate.SharedKeys.v26147, maskMove56), (EN.Certificate.SharedKeys.v26268, maskMove31), (EN.Certificate.SharedKeys.v26311, maskMove69), (EN.Certificate.SharedKeys.v26378, maskMove32), (EN.Certificate.SharedKeys.v27113, maskMove57), (EN.Certificate.SharedKeys.v27191, maskMove33), (EN.Certificate.SharedKeys.v27496, maskMove76), (EN.Certificate.SharedKeys.v27596, maskMove38), (EN.Certificate.SharedKeys.v27798, maskMove60), (EN.Certificate.SharedKeys.v27920, maskMove39), (EN.Certificate.SharedKeys.v28583, maskMove71), (EN.Certificate.SharedKeys.v28649, maskMove40), (EN.Certificate.SharedKeys.v29264, maskMove61), (EN.Certificate.SharedKeys.v29342, maskMove41), (EN.Certificate.SharedKeys.v29749, maskMove77), (EN.Certificate.SharedKeys.v29815, maskMove46), (EN.Certificate.SharedKeys.v29937, maskMove64), (EN.Certificate.SharedKeys.v29983, maskMove47), (EN.Certificate.SharedKeys.v30021, maskMove73), (EN.Certificate.SharedKeys.v30064, maskMove48), (EN.Certificate.SharedKeys.v30140, maskMove65), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-816521) 67108864, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05653, maskMove17), (EN.Certificate.SharedKeys.v18111, maskMove78), (EN.Certificate.SharedKeys.v18335, maskMove26), (EN.Certificate.SharedKeys.v22258, maskMove54), (EN.Certificate.SharedKeys.v22426, maskMove27), (EN.Certificate.SharedKeys.v19131, maskMove68), (EN.Certificate.SharedKeys.v19287, maskMove28), (EN.Certificate.SharedKeys.v22993, maskMove55), (EN.Certificate.SharedKeys.v23109, maskMove29), (EN.Certificate.SharedKeys.v25665, maskMove75), (EN.Certificate.SharedKeys.v25718, maskMove30), (EN.Certificate.SharedKeys.v26147, maskMove56), (EN.Certificate.SharedKeys.v26268, maskMove31), (EN.Certificate.SharedKeys.v26311, maskMove69), (EN.Certificate.SharedKeys.v26378, maskMove32), (EN.Certificate.SharedKeys.v27113, maskMove57), (EN.Certificate.SharedKeys.v27191, maskMove33), (EN.Certificate.SharedKeys.v27630, maskMove79), (EN.Certificate.SharedKeys.v27686, maskMove42), (EN.Certificate.SharedKeys.v28705, maskMove62), (EN.Certificate.SharedKeys.v28771, maskMove43), (EN.Certificate.SharedKeys.v27960, maskMove72), (EN.Certificate.SharedKeys.v28027, maskMove44), (EN.Certificate.SharedKeys.v29409, maskMove63), (EN.Certificate.SharedKeys.v29487, maskMove45), (EN.Certificate.SharedKeys.v29749, maskMove77), (EN.Certificate.SharedKeys.v29815, maskMove46), (EN.Certificate.SharedKeys.v29937, maskMove64), (EN.Certificate.SharedKeys.v29983, maskMove47), (EN.Certificate.SharedKeys.v30021, maskMove73), (EN.Certificate.SharedKeys.v30064, maskMove48), (EN.Certificate.SharedKeys.v30140, maskMove65), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1014799) 33554432, #[(⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05652, maskMove17), (EN.Certificate.SharedKeys.v24507, maskMove80), (EN.Certificate.SharedKeys.v24590, maskMove34), (EN.Certificate.SharedKeys.v24875, maskMove58), (EN.Certificate.SharedKeys.v24977, maskMove35), (EN.Certificate.SharedKeys.v24919, maskMove70), (EN.Certificate.SharedKeys.v25011, maskMove36), (EN.Certificate.SharedKeys.v27325, maskMove59), (EN.Certificate.SharedKeys.v27366, maskMove37), (EN.Certificate.SharedKeys.v27496, maskMove76), (EN.Certificate.SharedKeys.v27596, maskMove38), (EN.Certificate.SharedKeys.v27798, maskMove60), (EN.Certificate.SharedKeys.v27920, maskMove39), (EN.Certificate.SharedKeys.v28583, maskMove71), (EN.Certificate.SharedKeys.v28649, maskMove40), (EN.Certificate.SharedKeys.v29264, maskMove61), (EN.Certificate.SharedKeys.v29342, maskMove41), (EN.Certificate.SharedKeys.v27630, maskMove79), (EN.Certificate.SharedKeys.v27686, maskMove42), (EN.Certificate.SharedKeys.v28705, maskMove62), (EN.Certificate.SharedKeys.v28771, maskMove43), (EN.Certificate.SharedKeys.v27960, maskMove72), (EN.Certificate.SharedKeys.v28027, maskMove44), (EN.Certificate.SharedKeys.v29409, maskMove63), (EN.Certificate.SharedKeys.v29487, maskMove45), (EN.Certificate.SharedKeys.v29749, maskMove77), (EN.Certificate.SharedKeys.v29815, maskMove46), (EN.Certificate.SharedKeys.v29937, maskMove64), (EN.Certificate.SharedKeys.v29983, maskMove47), (EN.Certificate.SharedKeys.v30021, maskMove73), (EN.Certificate.SharedKeys.v30064, maskMove48), (EN.Certificate.SharedKeys.v30140, maskMove65), (EN.Certificate.SharedKeys.v30231, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3146231) 67108864, #[(⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02710, maskMove0), (EN.Certificate.SharedKeys.v05664, maskMove81), (EN.Certificate.SharedKeys.v07676, maskMove82), (EN.Certificate.SharedKeys.v09724, maskMove83), (EN.Certificate.SharedKeys.v10577, maskMove84), (EN.Certificate.SharedKeys.v07834, maskMove85), (EN.Certificate.SharedKeys.v10655, maskMove86), (EN.Certificate.SharedKeys.v12978, maskMove87), (EN.Certificate.SharedKeys.v13767, maskMove88), (EN.Certificate.SharedKeys.v10043, maskMove3), (EN.Certificate.SharedKeys.v13118, maskMove4), (EN.Certificate.SharedKeys.v13576, maskMove7), (EN.Certificate.SharedKeys.v13949, maskMove8), (EN.Certificate.SharedKeys.v11215, maskMove11), (EN.Certificate.SharedKeys.v13984, maskMove12), (EN.Certificate.SharedKeys.v14868, maskMove89), (EN.Certificate.SharedKeys.v15099, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-492215) 16777216, #[(⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02715, maskMove0), (EN.Certificate.SharedKeys.v05579, maskMove17), (EN.Certificate.SharedKeys.v07676, maskMove82), (EN.Certificate.SharedKeys.v07805, maskMove90), (EN.Certificate.SharedKeys.v10577, maskMove84), (EN.Certificate.SharedKeys.v09642, maskMove91), (EN.Certificate.SharedKeys.v10655, maskMove86), (EN.Certificate.SharedKeys.v12913, maskMove92), (EN.Certificate.SharedKeys.v13767, maskMove88), (EN.Certificate.SharedKeys.v09942, maskMove2), (EN.Certificate.SharedKeys.v13118, maskMove4), (EN.Certificate.SharedKeys.v11185, maskMove6), (EN.Certificate.SharedKeys.v13949, maskMove8), (EN.Certificate.SharedKeys.v13477, maskMove10), (EN.Certificate.SharedKeys.v13984, maskMove12), (EN.Certificate.SharedKeys.v14847, maskMove14), (EN.Certificate.SharedKeys.v15099, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-853651) 67108864, #[(⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02708, maskMove0), (EN.Certificate.SharedKeys.v06219, maskMove93), (EN.Certificate.SharedKeys.v09642, maskMove91), (EN.Certificate.SharedKeys.v07834, maskMove85), (EN.Certificate.SharedKeys.v10655, maskMove86), (EN.Certificate.SharedKeys.v12525, maskMove94), (EN.Certificate.SharedKeys.v12913, maskMove92), (EN.Certificate.SharedKeys.v12978, maskMove87), (EN.Certificate.SharedKeys.v13767, maskMove88), (EN.Certificate.SharedKeys.v10285, maskMove9), (EN.Certificate.SharedKeys.v13477, maskMove10), (EN.Certificate.SharedKeys.v11215, maskMove11), (EN.Certificate.SharedKeys.v13984, maskMove12), (EN.Certificate.SharedKeys.v14663, maskMove95), (EN.Certificate.SharedKeys.v14847, maskMove14), (EN.Certificate.SharedKeys.v14868, maskMove89), (EN.Certificate.SharedKeys.v15099, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2853721) 33554432, #[(⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02709, maskMove0), (EN.Certificate.SharedKeys.v06288, maskMove96), (EN.Certificate.SharedKeys.v07805, maskMove90), (EN.Certificate.SharedKeys.v09724, maskMove83), (EN.Certificate.SharedKeys.v10577, maskMove84), (EN.Certificate.SharedKeys.v12525, maskMove94), (EN.Certificate.SharedKeys.v12913, maskMove92), (EN.Certificate.SharedKeys.v12978, maskMove87), (EN.Certificate.SharedKeys.v13767, maskMove88), (EN.Certificate.SharedKeys.v10350, maskMove97), (EN.Certificate.SharedKeys.v11185, maskMove6), (EN.Certificate.SharedKeys.v13576, maskMove7), (EN.Certificate.SharedKeys.v13949, maskMove8), (EN.Certificate.SharedKeys.v14663, maskMove95), (EN.Certificate.SharedKeys.v14847, maskMove14), (EN.Certificate.SharedKeys.v14868, maskMove89), (EN.Certificate.SharedKeys.v15099, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5562693) 67108864, #[(⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02707, maskMove0), (EN.Certificate.SharedKeys.v08328, maskMove1), (EN.Certificate.SharedKeys.v09942, maskMove2), (EN.Certificate.SharedKeys.v10043, maskMove3), (EN.Certificate.SharedKeys.v13118, maskMove4), (EN.Certificate.SharedKeys.v10350, maskMove97), (EN.Certificate.SharedKeys.v11185, maskMove6), (EN.Certificate.SharedKeys.v13576, maskMove7), (EN.Certificate.SharedKeys.v13949, maskMove8), (EN.Certificate.SharedKeys.v10285, maskMove9), (EN.Certificate.SharedKeys.v13477, maskMove10), (EN.Certificate.SharedKeys.v11215, maskMove11), (EN.Certificate.SharedKeys.v13984, maskMove12), (EN.Certificate.SharedKeys.v14663, maskMove95), (EN.Certificate.SharedKeys.v14847, maskMove14), (EN.Certificate.SharedKeys.v14868, maskMove89), (EN.Certificate.SharedKeys.v15099, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1759045) 33554432, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05664, maskMove17), (EN.Certificate.SharedKeys.v16372, maskMove18), (EN.Certificate.SharedKeys.v17161, maskMove19), (EN.Certificate.SharedKeys.v17191, maskMove20), (EN.Certificate.SharedKeys.v18780, maskMove21), (EN.Certificate.SharedKeys.v18273, maskMove22), (EN.Certificate.SharedKeys.v19191, maskMove23), (EN.Certificate.SharedKeys.v22387, maskMove24), (EN.Certificate.SharedKeys.v23065, maskMove25), (EN.Certificate.SharedKeys.v18341, maskMove26), (EN.Certificate.SharedKeys.v22425, maskMove27), (EN.Certificate.SharedKeys.v19286, maskMove28), (EN.Certificate.SharedKeys.v23107, maskMove29), (EN.Certificate.SharedKeys.v25723, maskMove30), (EN.Certificate.SharedKeys.v26271, maskMove31), (EN.Certificate.SharedKeys.v26377, maskMove32), (EN.Certificate.SharedKeys.v27192, maskMove33), (EN.Certificate.SharedKeys.v24591, maskMove34), (EN.Certificate.SharedKeys.v24979, maskMove35), (EN.Certificate.SharedKeys.v25010, maskMove36), (EN.Certificate.SharedKeys.v27369, maskMove37), (EN.Certificate.SharedKeys.v27599, maskMove38), (EN.Certificate.SharedKeys.v27923, maskMove39), (EN.Certificate.SharedKeys.v28650, maskMove40), (EN.Certificate.SharedKeys.v29343, maskMove41), (EN.Certificate.SharedKeys.v27685, maskMove42), (EN.Certificate.SharedKeys.v28770, maskMove43), (EN.Certificate.SharedKeys.v28026, maskMove44), (EN.Certificate.SharedKeys.v29486, maskMove45), (EN.Certificate.SharedKeys.v29816, maskMove46), (EN.Certificate.SharedKeys.v29984, maskMove47), (EN.Certificate.SharedKeys.v30064, maskMove98), (EN.Certificate.SharedKeys.v30232, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (835847) 33554432, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05663, maskMove17), (EN.Certificate.SharedKeys.v16923, maskMove50), (EN.Certificate.SharedKeys.v17161, maskMove19), (EN.Certificate.SharedKeys.v18667, maskMove51), (EN.Certificate.SharedKeys.v18780, maskMove21), (EN.Certificate.SharedKeys.v19011, maskMove52), (EN.Certificate.SharedKeys.v19191, maskMove23), (EN.Certificate.SharedKeys.v22946, maskMove53), (EN.Certificate.SharedKeys.v23065, maskMove25), (EN.Certificate.SharedKeys.v22257, maskMove54), (EN.Certificate.SharedKeys.v22425, maskMove27), (EN.Certificate.SharedKeys.v22991, maskMove55), (EN.Certificate.SharedKeys.v23107, maskMove29), (EN.Certificate.SharedKeys.v26150, maskMove56), (EN.Certificate.SharedKeys.v26271, maskMove31), (EN.Certificate.SharedKeys.v27114, maskMove57), (EN.Certificate.SharedKeys.v27192, maskMove33), (EN.Certificate.SharedKeys.v24880, maskMove58), (EN.Certificate.SharedKeys.v24979, maskMove35), (EN.Certificate.SharedKeys.v27327, maskMove59), (EN.Certificate.SharedKeys.v27369, maskMove37), (EN.Certificate.SharedKeys.v27802, maskMove60), (EN.Certificate.SharedKeys.v27923, maskMove39), (EN.Certificate.SharedKeys.v29265, maskMove61), (EN.Certificate.SharedKeys.v29343, maskMove41), (EN.Certificate.SharedKeys.v28704, maskMove62), (EN.Certificate.SharedKeys.v28770, maskMove43), (EN.Certificate.SharedKeys.v29408, maskMove63), (EN.Certificate.SharedKeys.v29486, maskMove45), (EN.Certificate.SharedKeys.v29938, maskMove64), (EN.Certificate.SharedKeys.v29984, maskMove47), (EN.Certificate.SharedKeys.v30141, maskMove65), (EN.Certificate.SharedKeys.v30232, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (5860799) 67108864, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05662, maskMove17), (EN.Certificate.SharedKeys.v16960, maskMove66), (EN.Certificate.SharedKeys.v17191, maskMove20), (EN.Certificate.SharedKeys.v18667, maskMove51), (EN.Certificate.SharedKeys.v18780, maskMove21), (EN.Certificate.SharedKeys.v22213, maskMove67), (EN.Certificate.SharedKeys.v22387, maskMove24), (EN.Certificate.SharedKeys.v22946, maskMove53), (EN.Certificate.SharedKeys.v23065, maskMove25), (EN.Certificate.SharedKeys.v19130, maskMove68), (EN.Certificate.SharedKeys.v19286, maskMove28), (EN.Certificate.SharedKeys.v22991, maskMove55), (EN.Certificate.SharedKeys.v23107, maskMove29), (EN.Certificate.SharedKeys.v26308, maskMove69), (EN.Certificate.SharedKeys.v26377, maskMove32), (EN.Certificate.SharedKeys.v27114, maskMove57), (EN.Certificate.SharedKeys.v27192, maskMove33), (EN.Certificate.SharedKeys.v24918, maskMove70), (EN.Certificate.SharedKeys.v25010, maskMove36), (EN.Certificate.SharedKeys.v27327, maskMove59), (EN.Certificate.SharedKeys.v27369, maskMove37), (EN.Certificate.SharedKeys.v28584, maskMove71), (EN.Certificate.SharedKeys.v28650, maskMove40), (EN.Certificate.SharedKeys.v29265, maskMove61), (EN.Certificate.SharedKeys.v29343, maskMove41), (EN.Certificate.SharedKeys.v27957, maskMove72), (EN.Certificate.SharedKeys.v28026, maskMove44), (EN.Certificate.SharedKeys.v29408, maskMove63), (EN.Certificate.SharedKeys.v29486, maskMove45), (EN.Certificate.SharedKeys.v30021, maskMove99), (EN.Certificate.SharedKeys.v30064, maskMove98), (EN.Certificate.SharedKeys.v30141, maskMove65), (EN.Certificate.SharedKeys.v30232, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1883609) 16777216, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05661, maskMove17), (EN.Certificate.SharedKeys.v18047, maskMove74), (EN.Certificate.SharedKeys.v18273, maskMove22), (EN.Certificate.SharedKeys.v19011, maskMove52), (EN.Certificate.SharedKeys.v19191, maskMove23), (EN.Certificate.SharedKeys.v22213, maskMove67), (EN.Certificate.SharedKeys.v22387, maskMove24), (EN.Certificate.SharedKeys.v22946, maskMove53), (EN.Certificate.SharedKeys.v23065, maskMove25), (EN.Certificate.SharedKeys.v25663, maskMove100), (EN.Certificate.SharedKeys.v25723, maskMove30), (EN.Certificate.SharedKeys.v26150, maskMove56), (EN.Certificate.SharedKeys.v26271, maskMove31), (EN.Certificate.SharedKeys.v26308, maskMove69), (EN.Certificate.SharedKeys.v26377, maskMove32), (EN.Certificate.SharedKeys.v27114, maskMove57), (EN.Certificate.SharedKeys.v27192, maskMove33), (EN.Certificate.SharedKeys.v27499, maskMove76), (EN.Certificate.SharedKeys.v27599, maskMove38), (EN.Certificate.SharedKeys.v27802, maskMove60), (EN.Certificate.SharedKeys.v27923, maskMove39), (EN.Certificate.SharedKeys.v28584, maskMove71), (EN.Certificate.SharedKeys.v28650, maskMove40), (EN.Certificate.SharedKeys.v29265, maskMove61), (EN.Certificate.SharedKeys.v29343, maskMove41), (EN.Certificate.SharedKeys.v29750, maskMove77), (EN.Certificate.SharedKeys.v29816, maskMove46), (EN.Certificate.SharedKeys.v29938, maskMove64), (EN.Certificate.SharedKeys.v29984, maskMove47), (EN.Certificate.SharedKeys.v30021, maskMove99), (EN.Certificate.SharedKeys.v30064, maskMove98), (EN.Certificate.SharedKeys.v30141, maskMove65), (EN.Certificate.SharedKeys.v30232, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4970377) 67108864, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05660, maskMove0), (EN.Certificate.SharedKeys.v18117, maskMove1), (EN.Certificate.SharedKeys.v18341, maskMove2), (EN.Certificate.SharedKeys.v22257, maskMove3), (EN.Certificate.SharedKeys.v22425, maskMove4), (EN.Certificate.SharedKeys.v19130, maskMove5), (EN.Certificate.SharedKeys.v19286, maskMove6), (EN.Certificate.SharedKeys.v22991, maskMove7), (EN.Certificate.SharedKeys.v23107, maskMove8), (EN.Certificate.SharedKeys.v25663, maskMove9), (EN.Certificate.SharedKeys.v25723, maskMove10), (EN.Certificate.SharedKeys.v26150, maskMove11), (EN.Certificate.SharedKeys.v26271, maskMove12), (EN.Certificate.SharedKeys.v26308, maskMove13), (EN.Certificate.SharedKeys.v26377, maskMove14), (EN.Certificate.SharedKeys.v27114, maskMove15), (EN.Certificate.SharedKeys.v27192, maskMove16), (EN.Certificate.SharedKeys.v27627, maskMove17), (EN.Certificate.SharedKeys.v27685, maskMove18), (EN.Certificate.SharedKeys.v28704, maskMove19), (EN.Certificate.SharedKeys.v28770, maskMove20), (EN.Certificate.SharedKeys.v27957, maskMove21), (EN.Certificate.SharedKeys.v28026, maskMove22), (EN.Certificate.SharedKeys.v29408, maskMove23), (EN.Certificate.SharedKeys.v29486, maskMove24), (EN.Certificate.SharedKeys.v29750, maskMove25), (EN.Certificate.SharedKeys.v29816, maskMove26), (EN.Certificate.SharedKeys.v29938, maskMove27), (EN.Certificate.SharedKeys.v29984, maskMove28), (EN.Certificate.SharedKeys.v30021, maskMove29), (EN.Certificate.SharedKeys.v30064, maskMove30), (EN.Certificate.SharedKeys.v30141, maskMove31), (EN.Certificate.SharedKeys.v30232, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2494775) 67108864, #[(⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05659, maskMove0), (EN.Certificate.SharedKeys.v24508, maskMove33), (EN.Certificate.SharedKeys.v24591, maskMove34), (EN.Certificate.SharedKeys.v24880, maskMove35), (EN.Certificate.SharedKeys.v24979, maskMove36), (EN.Certificate.SharedKeys.v24918, maskMove37), (EN.Certificate.SharedKeys.v25010, maskMove38), (EN.Certificate.SharedKeys.v27327, maskMove39), (EN.Certificate.SharedKeys.v27369, maskMove40), (EN.Certificate.SharedKeys.v27499, maskMove41), (EN.Certificate.SharedKeys.v27599, maskMove42), (EN.Certificate.SharedKeys.v27802, maskMove43), (EN.Certificate.SharedKeys.v27923, maskMove44), (EN.Certificate.SharedKeys.v28584, maskMove45), (EN.Certificate.SharedKeys.v28650, maskMove46), (EN.Certificate.SharedKeys.v29265, maskMove47), (EN.Certificate.SharedKeys.v29343, maskMove48), (EN.Certificate.SharedKeys.v27627, maskMove17), (EN.Certificate.SharedKeys.v27685, maskMove18), (EN.Certificate.SharedKeys.v28704, maskMove19), (EN.Certificate.SharedKeys.v28770, maskMove20), (EN.Certificate.SharedKeys.v27957, maskMove21), (EN.Certificate.SharedKeys.v28026, maskMove22), (EN.Certificate.SharedKeys.v29408, maskMove23), (EN.Certificate.SharedKeys.v29486, maskMove24), (EN.Certificate.SharedKeys.v29750, maskMove25), (EN.Certificate.SharedKeys.v29816, maskMove26), (EN.Certificate.SharedKeys.v29938, maskMove27), (EN.Certificate.SharedKeys.v29984, maskMove28), (EN.Certificate.SharedKeys.v30021, maskMove29), (EN.Certificate.SharedKeys.v30064, maskMove30), (EN.Certificate.SharedKeys.v30141, maskMove31), (EN.Certificate.SharedKeys.v30232, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-74395) 16777216, #[(⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02731, maskMove49), (EN.Certificate.SharedKeys.v05671, maskMove50), (EN.Certificate.SharedKeys.v07683, maskMove51), (EN.Certificate.SharedKeys.v09738, maskMove52), (EN.Certificate.SharedKeys.v10584, maskMove53), (EN.Certificate.SharedKeys.v07866, maskMove54), (EN.Certificate.SharedKeys.v10690, maskMove55), (EN.Certificate.SharedKeys.v12990, maskMove56), (EN.Certificate.SharedKeys.v13774, maskMove57), (EN.Certificate.SharedKeys.v09987, maskMove58), (EN.Certificate.SharedKeys.v13059, maskMove59), (EN.Certificate.SharedKeys.v13523, maskMove60), (EN.Certificate.SharedKeys.v13898, maskMove61), (EN.Certificate.SharedKeys.v11249, maskMove62), (EN.Certificate.SharedKeys.v14044, maskMove63), (EN.Certificate.SharedKeys.v14874, maskMove64), (EN.Certificate.SharedKeys.v15106, maskMove65)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (177963) 33554432, #[(⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02736, maskMove49), (EN.Certificate.SharedKeys.v05586, maskMove0), (EN.Certificate.SharedKeys.v07683, maskMove51), (EN.Certificate.SharedKeys.v07752, maskMove66), (EN.Certificate.SharedKeys.v10584, maskMove53), (EN.Certificate.SharedKeys.v09670, maskMove67), (EN.Certificate.SharedKeys.v10690, maskMove55), (EN.Certificate.SharedKeys.v12933, maskMove68), (EN.Certificate.SharedKeys.v13774, maskMove57), (EN.Certificate.SharedKeys.v09802, maskMove69), (EN.Certificate.SharedKeys.v13059, maskMove59), (EN.Certificate.SharedKeys.v11078, maskMove70), (EN.Certificate.SharedKeys.v13898, maskMove61), (EN.Certificate.SharedKeys.v13604, maskMove71), (EN.Certificate.SharedKeys.v14044, maskMove63), (EN.Certificate.SharedKeys.v14783, maskMove72), (EN.Certificate.SharedKeys.v15106, maskMove65)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-149335) 16777216, #[(⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02729, maskMove49), (EN.Certificate.SharedKeys.v06401, maskMove73), (EN.Certificate.SharedKeys.v09670, maskMove67), (EN.Certificate.SharedKeys.v07866, maskMove54), (EN.Certificate.SharedKeys.v10690, maskMove55), (EN.Certificate.SharedKeys.v12571, maskMove74), (EN.Certificate.SharedKeys.v12933, maskMove68), (EN.Certificate.SharedKeys.v12990, maskMove56), (EN.Certificate.SharedKeys.v13774, maskMove57), (EN.Certificate.SharedKeys.v10377, maskMove75), (EN.Certificate.SharedKeys.v13604, maskMove71), (EN.Certificate.SharedKeys.v11249, maskMove62), (EN.Certificate.SharedKeys.v14044, maskMove63), (EN.Certificate.SharedKeys.v14651, maskMove76), (EN.Certificate.SharedKeys.v14783, maskMove72), (EN.Certificate.SharedKeys.v14874, maskMove64), (EN.Certificate.SharedKeys.v15106, maskMove65)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-266073) 33554432, #[(⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02730, maskMove49), (EN.Certificate.SharedKeys.v06365, maskMove77), (EN.Certificate.SharedKeys.v07752, maskMove66), (EN.Certificate.SharedKeys.v09738, maskMove52), (EN.Certificate.SharedKeys.v10584, maskMove53), (EN.Certificate.SharedKeys.v12571, maskMove74), (EN.Certificate.SharedKeys.v12933, maskMove68), (EN.Certificate.SharedKeys.v12990, maskMove56), (EN.Certificate.SharedKeys.v13774, maskMove57), (EN.Certificate.SharedKeys.v10356, maskMove78), (EN.Certificate.SharedKeys.v11078, maskMove70), (EN.Certificate.SharedKeys.v13523, maskMove60), (EN.Certificate.SharedKeys.v13898, maskMove61), (EN.Certificate.SharedKeys.v14651, maskMove76), (EN.Certificate.SharedKeys.v14783, maskMove72), (EN.Certificate.SharedKeys.v14874, maskMove64), (EN.Certificate.SharedKeys.v15106, maskMove65)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (374359) 33554432, #[(⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02728, maskMove49), (EN.Certificate.SharedKeys.v08230, maskMove79), (EN.Certificate.SharedKeys.v09802, maskMove69), (EN.Certificate.SharedKeys.v09987, maskMove58), (EN.Certificate.SharedKeys.v13059, maskMove59), (EN.Certificate.SharedKeys.v10356, maskMove78), (EN.Certificate.SharedKeys.v11078, maskMove70), (EN.Certificate.SharedKeys.v13523, maskMove60), (EN.Certificate.SharedKeys.v13898, maskMove61), (EN.Certificate.SharedKeys.v10377, maskMove75), (EN.Certificate.SharedKeys.v13604, maskMove71), (EN.Certificate.SharedKeys.v11249, maskMove62), (EN.Certificate.SharedKeys.v14044, maskMove63), (EN.Certificate.SharedKeys.v14651, maskMove76), (EN.Certificate.SharedKeys.v14783, maskMove72), (EN.Certificate.SharedKeys.v14874, maskMove64), (EN.Certificate.SharedKeys.v15106, maskMove65)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-174033) 16777216, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05671, maskMove0), (EN.Certificate.SharedKeys.v16373, maskMove80), (EN.Certificate.SharedKeys.v17162, maskMove81), (EN.Certificate.SharedKeys.v17196, maskMove82), (EN.Certificate.SharedKeys.v18785, maskMove83), (EN.Certificate.SharedKeys.v18275, maskMove84), (EN.Certificate.SharedKeys.v19192, maskMove85), (EN.Certificate.SharedKeys.v22389, maskMove86), (EN.Certificate.SharedKeys.v23066, maskMove87), (EN.Certificate.SharedKeys.v18333, maskMove2), (EN.Certificate.SharedKeys.v22431, maskMove4), (EN.Certificate.SharedKeys.v19291, maskMove6), (EN.Certificate.SharedKeys.v23116, maskMove8), (EN.Certificate.SharedKeys.v25717, maskMove10), (EN.Certificate.SharedKeys.v26272, maskMove12), (EN.Certificate.SharedKeys.v26381, maskMove14), (EN.Certificate.SharedKeys.v27193, maskMove16), (EN.Certificate.SharedKeys.v24593, maskMove34), (EN.Certificate.SharedKeys.v24980, maskMove36), (EN.Certificate.SharedKeys.v25015, maskMove38), (EN.Certificate.SharedKeys.v27370, maskMove40), (EN.Certificate.SharedKeys.v27600, maskMove42), (EN.Certificate.SharedKeys.v27924, maskMove44), (EN.Certificate.SharedKeys.v28651, maskMove46), (EN.Certificate.SharedKeys.v29344, maskMove48), (EN.Certificate.SharedKeys.v27689, maskMove18), (EN.Certificate.SharedKeys.v28774, maskMove20), (EN.Certificate.SharedKeys.v28030, maskMove22), (EN.Certificate.SharedKeys.v29490, maskMove24), (EN.Certificate.SharedKeys.v29817, maskMove26), (EN.Certificate.SharedKeys.v29985, maskMove28), (EN.Certificate.SharedKeys.v30065, maskMove88), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-155719) 33554432, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05670, maskMove0), (EN.Certificate.SharedKeys.v16924, maskMove89), (EN.Certificate.SharedKeys.v17162, maskMove81), (EN.Certificate.SharedKeys.v18672, maskMove90), (EN.Certificate.SharedKeys.v18785, maskMove83), (EN.Certificate.SharedKeys.v19013, maskMove91), (EN.Certificate.SharedKeys.v19192, maskMove85), (EN.Certificate.SharedKeys.v22948, maskMove92), (EN.Certificate.SharedKeys.v23066, maskMove87), (EN.Certificate.SharedKeys.v22265, maskMove3), (EN.Certificate.SharedKeys.v22431, maskMove4), (EN.Certificate.SharedKeys.v23007, maskMove7), (EN.Certificate.SharedKeys.v23116, maskMove8), (EN.Certificate.SharedKeys.v26151, maskMove11), (EN.Certificate.SharedKeys.v26272, maskMove12), (EN.Certificate.SharedKeys.v27115, maskMove15), (EN.Certificate.SharedKeys.v27193, maskMove16), (EN.Certificate.SharedKeys.v24881, maskMove35), (EN.Certificate.SharedKeys.v24980, maskMove36), (EN.Certificate.SharedKeys.v27329, maskMove39), (EN.Certificate.SharedKeys.v27370, maskMove40), (EN.Certificate.SharedKeys.v27804, maskMove43), (EN.Certificate.SharedKeys.v27924, maskMove44), (EN.Certificate.SharedKeys.v29266, maskMove47), (EN.Certificate.SharedKeys.v29344, maskMove48), (EN.Certificate.SharedKeys.v28708, maskMove19), (EN.Certificate.SharedKeys.v28774, maskMove20), (EN.Certificate.SharedKeys.v29412, maskMove23), (EN.Certificate.SharedKeys.v29490, maskMove24), (EN.Certificate.SharedKeys.v29939, maskMove27), (EN.Certificate.SharedKeys.v29985, maskMove28), (EN.Certificate.SharedKeys.v30142, maskMove31), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-736747) 67108864, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05669, maskMove0), (EN.Certificate.SharedKeys.v16968, maskMove93), (EN.Certificate.SharedKeys.v17196, maskMove82), (EN.Certificate.SharedKeys.v18672, maskMove90), (EN.Certificate.SharedKeys.v18785, maskMove83), (EN.Certificate.SharedKeys.v22216, maskMove94), (EN.Certificate.SharedKeys.v22389, maskMove86), (EN.Certificate.SharedKeys.v22948, maskMove92), (EN.Certificate.SharedKeys.v23066, maskMove87), (EN.Certificate.SharedKeys.v19140, maskMove5), (EN.Certificate.SharedKeys.v19291, maskMove6), (EN.Certificate.SharedKeys.v23007, maskMove7), (EN.Certificate.SharedKeys.v23116, maskMove8), (EN.Certificate.SharedKeys.v26315, maskMove13), (EN.Certificate.SharedKeys.v26381, maskMove14), (EN.Certificate.SharedKeys.v27115, maskMove15), (EN.Certificate.SharedKeys.v27193, maskMove16), (EN.Certificate.SharedKeys.v24928, maskMove37), (EN.Certificate.SharedKeys.v25015, maskMove38), (EN.Certificate.SharedKeys.v27329, maskMove39), (EN.Certificate.SharedKeys.v27370, maskMove40), (EN.Certificate.SharedKeys.v28585, maskMove45), (EN.Certificate.SharedKeys.v28651, maskMove46), (EN.Certificate.SharedKeys.v29266, maskMove47), (EN.Certificate.SharedKeys.v29344, maskMove48), (EN.Certificate.SharedKeys.v27964, maskMove21), (EN.Certificate.SharedKeys.v28030, maskMove22), (EN.Certificate.SharedKeys.v29412, maskMove23), (EN.Certificate.SharedKeys.v29490, maskMove24), (EN.Certificate.SharedKeys.v30022, maskMove95), (EN.Certificate.SharedKeys.v30065, maskMove88), (EN.Certificate.SharedKeys.v30142, maskMove31), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-607391) 33554432, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05668, maskMove0), (EN.Certificate.SharedKeys.v18054, maskMove96), (EN.Certificate.SharedKeys.v18275, maskMove84), (EN.Certificate.SharedKeys.v19013, maskMove91), (EN.Certificate.SharedKeys.v19192, maskMove85), (EN.Certificate.SharedKeys.v22216, maskMove94), (EN.Certificate.SharedKeys.v22389, maskMove86), (EN.Certificate.SharedKeys.v22948, maskMove92), (EN.Certificate.SharedKeys.v23066, maskMove87), (EN.Certificate.SharedKeys.v25664, maskMove97), (EN.Certificate.SharedKeys.v25717, maskMove10), (EN.Certificate.SharedKeys.v26151, maskMove11), (EN.Certificate.SharedKeys.v26272, maskMove12), (EN.Certificate.SharedKeys.v26315, maskMove13), (EN.Certificate.SharedKeys.v26381, maskMove14), (EN.Certificate.SharedKeys.v27115, maskMove15), (EN.Certificate.SharedKeys.v27193, maskMove16), (EN.Certificate.SharedKeys.v27500, maskMove41), (EN.Certificate.SharedKeys.v27600, maskMove42), (EN.Certificate.SharedKeys.v27804, maskMove43), (EN.Certificate.SharedKeys.v27924, maskMove44), (EN.Certificate.SharedKeys.v28585, maskMove45), (EN.Certificate.SharedKeys.v28651, maskMove46), (EN.Certificate.SharedKeys.v29266, maskMove47), (EN.Certificate.SharedKeys.v29344, maskMove48), (EN.Certificate.SharedKeys.v29751, maskMove25), (EN.Certificate.SharedKeys.v29817, maskMove26), (EN.Certificate.SharedKeys.v29939, maskMove27), (EN.Certificate.SharedKeys.v29985, maskMove28), (EN.Certificate.SharedKeys.v30022, maskMove95), (EN.Certificate.SharedKeys.v30065, maskMove88), (EN.Certificate.SharedKeys.v30142, maskMove31), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1289653) 67108864, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05667, maskMove0), (EN.Certificate.SharedKeys.v18109, maskMove1), (EN.Certificate.SharedKeys.v18333, maskMove2), (EN.Certificate.SharedKeys.v22265, maskMove3), (EN.Certificate.SharedKeys.v22431, maskMove4), (EN.Certificate.SharedKeys.v19140, maskMove5), (EN.Certificate.SharedKeys.v19291, maskMove6), (EN.Certificate.SharedKeys.v23007, maskMove7), (EN.Certificate.SharedKeys.v23116, maskMove8), (EN.Certificate.SharedKeys.v25664, maskMove97), (EN.Certificate.SharedKeys.v25717, maskMove10), (EN.Certificate.SharedKeys.v26151, maskMove11), (EN.Certificate.SharedKeys.v26272, maskMove12), (EN.Certificate.SharedKeys.v26315, maskMove13), (EN.Certificate.SharedKeys.v26381, maskMove14), (EN.Certificate.SharedKeys.v27115, maskMove15), (EN.Certificate.SharedKeys.v27193, maskMove16), (EN.Certificate.SharedKeys.v27634, maskMove17), (EN.Certificate.SharedKeys.v27689, maskMove18), (EN.Certificate.SharedKeys.v28708, maskMove19), (EN.Certificate.SharedKeys.v28774, maskMove20), (EN.Certificate.SharedKeys.v27964, maskMove21), (EN.Certificate.SharedKeys.v28030, maskMove22), (EN.Certificate.SharedKeys.v29412, maskMove23), (EN.Certificate.SharedKeys.v29490, maskMove24), (EN.Certificate.SharedKeys.v29751, maskMove25), (EN.Certificate.SharedKeys.v29817, maskMove26), (EN.Certificate.SharedKeys.v29939, maskMove27), (EN.Certificate.SharedKeys.v29985, maskMove28), (EN.Certificate.SharedKeys.v30022, maskMove95), (EN.Certificate.SharedKeys.v30065, maskMove88), (EN.Certificate.SharedKeys.v30142, maskMove31), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-163161) 67108864, #[(⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05666, maskMove0), (EN.Certificate.SharedKeys.v24510, maskMove33), (EN.Certificate.SharedKeys.v24593, maskMove34), (EN.Certificate.SharedKeys.v24881, maskMove35), (EN.Certificate.SharedKeys.v24980, maskMove36), (EN.Certificate.SharedKeys.v24928, maskMove37), (EN.Certificate.SharedKeys.v25015, maskMove38), (EN.Certificate.SharedKeys.v27329, maskMove39), (EN.Certificate.SharedKeys.v27370, maskMove40), (EN.Certificate.SharedKeys.v27500, maskMove41), (EN.Certificate.SharedKeys.v27600, maskMove42), (EN.Certificate.SharedKeys.v27804, maskMove43), (EN.Certificate.SharedKeys.v27924, maskMove44), (EN.Certificate.SharedKeys.v28585, maskMove45), (EN.Certificate.SharedKeys.v28651, maskMove46), (EN.Certificate.SharedKeys.v29266, maskMove47), (EN.Certificate.SharedKeys.v29344, maskMove48), (EN.Certificate.SharedKeys.v27634, maskMove17), (EN.Certificate.SharedKeys.v27689, maskMove18), (EN.Certificate.SharedKeys.v28708, maskMove19), (EN.Certificate.SharedKeys.v28774, maskMove20), (EN.Certificate.SharedKeys.v27964, maskMove21), (EN.Certificate.SharedKeys.v28030, maskMove22), (EN.Certificate.SharedKeys.v29412, maskMove23), (EN.Certificate.SharedKeys.v29490, maskMove24), (EN.Certificate.SharedKeys.v29751, maskMove25), (EN.Certificate.SharedKeys.v29817, maskMove26), (EN.Certificate.SharedKeys.v29939, maskMove27), (EN.Certificate.SharedKeys.v29985, maskMove28), (EN.Certificate.SharedKeys.v30022, maskMove95), (EN.Certificate.SharedKeys.v30065, maskMove88), (EN.Certificate.SharedKeys.v30142, maskMove31), (EN.Certificate.SharedKeys.v30233, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-538721) 33554432, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02765, maskMove49), (EN.Certificate.SharedKeys.v05678, maskMove50), (EN.Certificate.SharedKeys.v07705, maskMove51), (EN.Certificate.SharedKeys.v09731, maskMove98), (EN.Certificate.SharedKeys.v10619, maskMove53), (EN.Certificate.SharedKeys.v07860, maskMove54), (EN.Certificate.SharedKeys.v10704, maskMove55), (EN.Certificate.SharedKeys.v12997, maskMove56), (EN.Certificate.SharedKeys.v13800, maskMove57), (EN.Certificate.SharedKeys.v10008, maskMove58), (EN.Certificate.SharedKeys.v13086, maskMove59), (EN.Certificate.SharedKeys.v13542, maskMove60), (EN.Certificate.SharedKeys.v13917, maskMove61), (EN.Certificate.SharedKeys.v11242, maskMove62), (EN.Certificate.SharedKeys.v14024, maskMove63), (EN.Certificate.SharedKeys.v14879, maskMove64), (EN.Certificate.SharedKeys.v15118, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (866905) 33554432, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02770, maskMove49), (EN.Certificate.SharedKeys.v05614, maskMove0), (EN.Certificate.SharedKeys.v07705, maskMove51), (EN.Certificate.SharedKeys.v07772, maskMove66), (EN.Certificate.SharedKeys.v10619, maskMove53), (EN.Certificate.SharedKeys.v09682, maskMove67), (EN.Certificate.SharedKeys.v10704, maskMove55), (EN.Certificate.SharedKeys.v12952, maskMove68), (EN.Certificate.SharedKeys.v13800, maskMove57), (EN.Certificate.SharedKeys.v09851, maskMove69), (EN.Certificate.SharedKeys.v13086, maskMove59), (EN.Certificate.SharedKeys.v11104, maskMove70), (EN.Certificate.SharedKeys.v13917, maskMove61), (EN.Certificate.SharedKeys.v13583, maskMove71), (EN.Certificate.SharedKeys.v14024, maskMove63), (EN.Certificate.SharedKeys.v14815, maskMove72), (EN.Certificate.SharedKeys.v15118, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-861957) 16777216, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02763, maskMove49), (EN.Certificate.SharedKeys.v06296, maskMove73), (EN.Certificate.SharedKeys.v09682, maskMove67), (EN.Certificate.SharedKeys.v07860, maskMove54), (EN.Certificate.SharedKeys.v10704, maskMove55), (EN.Certificate.SharedKeys.v12541, maskMove99), (EN.Certificate.SharedKeys.v12952, maskMove68), (EN.Certificate.SharedKeys.v12997, maskMove56), (EN.Certificate.SharedKeys.v13800, maskMove57), (EN.Certificate.SharedKeys.v10330, maskMove75), (EN.Certificate.SharedKeys.v13583, maskMove71), (EN.Certificate.SharedKeys.v11242, maskMove62), (EN.Certificate.SharedKeys.v14024, maskMove63), (EN.Certificate.SharedKeys.v14667, maskMove100), (EN.Certificate.SharedKeys.v14815, maskMove72), (EN.Certificate.SharedKeys.v14879, maskMove64), (EN.Certificate.SharedKeys.v15118, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, ⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (221 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (701 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (762 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (957 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (958 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1749 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1883 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1885 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1916 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (1917 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (2014 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 0, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5941 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (5949 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (5950 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6010 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (6011 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (6014 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : canonicalTargetsOK (7100 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7101 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7103 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2429, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2429 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2429 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2925 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2926 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (2941 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (2942 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6827 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6829 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (6843 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (6845 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (6905 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (6909 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (7091 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (7094 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (7102 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (39541 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (39542 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (39549 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (39550 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (39673 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (39674 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (39678 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42101, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (42101 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (42109 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (42233 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (42233 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (42234 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (42238 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (43815 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (43815 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (43893 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (43895 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (43900 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44026 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44027 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (44281 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : indexedTargetsOK_seven (44341 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, indexedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : indexedTargetsOK_seven (44343 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, indexedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : indexedTargetsOK_seven (44348 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, indexedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : indexedTargetsOK_seven (44405 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, indexedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : indexedTargetsOK_seven (44407 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, indexedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : indexedTargetsOK_seven (44412 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, indexedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : indexedTargetsOK_seven (44474 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, indexedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : indexedTargetsOK_seven (44475 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, indexedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : indexedTargetsOK_seven (44476 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, indexedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : indexedTargetsOK_seven (44477 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, indexedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : indexedTargetsOK_seven (44538 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, indexedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : indexedTargetsOK_seven (44539 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, indexedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : indexedTargetsOK_seven (44540 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, indexedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : indexedTargetsOK_seven (44541 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, indexedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : indexedTargetsOK_seven (44858 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, indexedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : indexedTargetsOK_seven (44859 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, indexedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : indexedTargetsOK_seven (44922 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, indexedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : indexedTargetsOK_seven (44923 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, indexedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : indexedTargetsOK_seven (44924 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, indexedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : indexedTargetsOK_seven (44925 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, indexedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58, targetPart59, targetPart60, targetPart61, targetPart62, targetPart63, targetPart64, targetPart65, targetPart66, targetPart67, targetPart68, targetPart69, targetPart70, targetPart71, targetPart72, targetPart73, targetPart74, targetPart75, targetPart76, targetPart77, targetPart78, targetPart79, targetPart80, targetPart81, targetPart82]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (294271) 67108864, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (20, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (27, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (51, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (57, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (62, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (63, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (66, ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩), (67, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-695115) 16777216, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (28, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (29, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (49, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (34, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (51, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (57, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (35, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (54, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (42, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (60, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (62, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (63, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (66, ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩), (67, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-125009) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (69, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (75, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (78, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (82, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (83, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (114, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (622181) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (71, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩), (75, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (100, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (2821495) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (74, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (78, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (97, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (92, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (119, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-141817) 4194304, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (79, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (82, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (89, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (97, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (124, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-113377) 4194304, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (80, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (83, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (100, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (92, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (124, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (268531) 8388608, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (116, ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (119, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (477099) 16777216, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (31, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-208143) 16777216, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (30, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (10845) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩), (25, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (22, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (43, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (33, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2101921) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (21, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (26, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (32, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-384285) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (30, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (31, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (32, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (33, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-902667) 33554432, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (70, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (76, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (77, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (94, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (102, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (84, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (103, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (95, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (126, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (130, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (115, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (121, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (122, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (152, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (175, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (182, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-185503) 4194304, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (72, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (76, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (90, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (94, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (106, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (99, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (103, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (107, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (128, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (130, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (140, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (150, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (152, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (169, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1170373) 33554432, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (73, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (77, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (102, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (106, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (91, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (95, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (107, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (131, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (122, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (140, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (153, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (169, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (182, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (223 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (701 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (703 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (763 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (959 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1781 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1887 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1915 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1917 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (1919 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (2015 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5943 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (5951 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (6010 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6011 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (6015 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (7071 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7101 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7103 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7166 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (7167 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2431 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2927 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (2943 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (6827 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6829 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6831 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (6843 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (6845 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (6847 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (6907 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (6911 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (7091 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (7094 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (7102 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (7103 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (39541 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (39542 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (39543 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (39549 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (39550 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (39551 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (39673 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (39674 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (39678 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (39679 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (42101 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (42103 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (42109 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (42111 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (42233 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (42233 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (42234 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (42238 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (42239 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (43815 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (43815 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : indexedTargetsOK_seven (43839 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, indexedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : indexedTargetsOK_seven (43893 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, indexedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : indexedTargetsOK_seven (43895 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, indexedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : indexedTargetsOK_seven (43900 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, indexedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : indexedTargetsOK_seven (43903 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, indexedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : indexedTargetsOK_seven (44026 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, indexedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : indexedTargetsOK_seven (44027 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, indexedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : indexedTargetsOK_seven (44030 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, indexedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : indexedTargetsOK_seven (44031 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, indexedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : indexedTargetsOK_seven (44281 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, indexedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : indexedTargetsOK_seven (44287 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, indexedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : indexedTargetsOK_seven (44341 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, indexedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : indexedTargetsOK_seven (44343 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, indexedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : indexedTargetsOK_seven (44348 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, indexedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : indexedTargetsOK_seven (44351 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, indexedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : indexedTargetsOK_seven (44405 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, indexedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : indexedTargetsOK_seven (44407 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, indexedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : indexedTargetsOK_seven (44412 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, indexedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : indexedTargetsOK_seven (44415 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, indexedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : indexedTargetsOK_seven (44474 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, indexedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : indexedTargetsOK_seven (44475 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, indexedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : indexedTargetsOK_seven (44476 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, indexedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : indexedTargetsOK_seven (44477 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, indexedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : indexedTargetsOK_seven (44478 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, indexedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : indexedTargetsOK_seven (44479 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, indexedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : indexedTargetsOK_seven (44538 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, indexedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : indexedTargetsOK_seven (44539 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, indexedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : indexedTargetsOK_seven (44540 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, indexedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : indexedTargetsOK_seven (44541 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, indexedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : indexedTargetsOK_seven (44542 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, indexedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : indexedTargetsOK_seven (44543 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, indexedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : indexedTargetsOK_seven (44858 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, indexedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : indexedTargetsOK_seven (44859 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, indexedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : indexedTargetsOK_seven (44862 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, indexedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : indexedTargetsOK_seven (44863 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, indexedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def keys98 : List PatternKey := [⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK98 : indexedTargetsOK_seven (44922 : ActiveMask 5) keys98 = true := by
  decide +kernel

def targetPart98 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys98, indexedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK98⟩

def keys99 : List PatternKey := [⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK99 : indexedTargetsOK_seven (44923 : ActiveMask 5) keys99 = true := by
  decide +kernel

def targetPart99 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys99, indexedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK99⟩

def keys100 : List PatternKey := [⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK100 : indexedTargetsOK_seven (44924 : ActiveMask 5) keys100 = true := by
  decide +kernel

def targetPart100 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys100, indexedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK100⟩

def keys101 : List PatternKey := [⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK101 : indexedTargetsOK_seven (44925 : ActiveMask 5) keys101 = true := by
  decide +kernel

def targetPart101 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys101, indexedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK101⟩

def keys102 : List PatternKey := [⟨7, 44926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK102 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys102 = true := by
  decide +kernel

def targetPart102 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys102, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK102⟩

def keys103 : List PatternKey := [⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK103 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys103 = true := by
  decide +kernel

def targetPart103 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys103, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK103⟩

def keys104 : List PatternKey := [⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK104 : indexedTargetsOK_seven (45054 : ActiveMask 5) keys104 = true := by
  decide +kernel

def targetPart104 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys104, indexedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK104⟩

def keys105 : List PatternKey := [⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK105 : indexedTargetsOK_seven (45055 : ActiveMask 5) keys105 = true := by
  decide +kernel

def targetPart105 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys105, indexedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK105⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58, targetPart59, targetPart60, targetPart61, targetPart62, targetPart63, targetPart64, targetPart65, targetPart66, targetPart67, targetPart68, targetPart69, targetPart70, targetPart71, targetPart72, targetPart73, targetPart74, targetPart75, targetPart76, targetPart77, targetPart78, targetPart79, targetPart80, targetPart81, targetPart82, targetPart83, targetPart84, targetPart85, targetPart86, targetPart87, targetPart88, targetPart89, targetPart90, targetPart91, targetPart92, targetPart93, targetPart94, targetPart95, targetPart96, targetPart97, targetPart98, targetPart99, targetPart100, targetPart101, targetPart102, targetPart103, targetPart104, targetPart105]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-11131993) 67108864, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (68, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (72, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (78, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (82, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (86, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (90, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (94, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (114, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (116, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (118, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (119, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (120, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (135, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (142, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (171, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-8232529) 67108864, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (69, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (73, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (87, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (91, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (79, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (83, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (95, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (114, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (116, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (118, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (119, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (120, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (139, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (152, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (144, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (160, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (171, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-298523) 16777216, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (102, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (104, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (106, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (110, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (107, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (111, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (130, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (132, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (134, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (135, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (142, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (139, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (152, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (144, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (160, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (171, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-489817) 67108864, #[(⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (22, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (41, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (43, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (37, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (50, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (51, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (56, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (58, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-123411) 33554432, #[(⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (28, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (45, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (43, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (47, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (50, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (53, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (56, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-36001) 8388608, #[(⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (22, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (28, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (45, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (37, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (47, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (50, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (55, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (58, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-436131) 67108864, #[(⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (25, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (30, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (45, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (51, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (53, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (56, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (58, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-159123) 33554432, #[(⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (27, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (40, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (43, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (32, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (37, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (47, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (50, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (44, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (51, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (53, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (56, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (58, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-557411) 67108864, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (63, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (66, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (67, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (77, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (74, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (84, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (100, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (75, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (85, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (101, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (117, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (105, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (133, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (140, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (148, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-107591) 33554432, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (64, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (66, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (76, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (77, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (80, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (84, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (100, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (101, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (129, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (108, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (131, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (133, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (148, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (162, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (36711) 8388608, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (65, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (67, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (76, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (77, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (100, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (85, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (101, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (129, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (109, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (131, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (133, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (175, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-506565) 67108864, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (70, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (74, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (80, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (84, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (88, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (100, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (115, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (117, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (129, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (140, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (148, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (175, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1042571) 67108864, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (71, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (75, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (81, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (85, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (101, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (115, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (117, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (129, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (175, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (535649) 67108864, #[(⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (103, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (105, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (108, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (109, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (131, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (133, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (137, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (140, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (148, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (175, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-69757) 8388608, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (36, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (42, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (42, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (36, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (49, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (57, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (57, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1167345) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (18, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (29, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (36, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (42, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (46, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (49, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (54, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (57, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows06064
end
