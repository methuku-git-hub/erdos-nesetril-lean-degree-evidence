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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05824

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
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-793121) 16777216, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05507, maskMove0), (EN.Certificate.SharedKeys.v18028, maskMove1), (EN.Certificate.SharedKeys.v18255, maskMove2), (EN.Certificate.SharedKeys.v18988, maskMove3), (EN.Certificate.SharedKeys.v19146, maskMove4), (EN.Certificate.SharedKeys.v22183, maskMove5), (EN.Certificate.SharedKeys.v22359, maskMove6), (EN.Certificate.SharedKeys.v22918, maskMove7), (EN.Certificate.SharedKeys.v23013, maskMove8), (EN.Certificate.SharedKeys.v25648, maskMove9), (EN.Certificate.SharedKeys.v25698, maskMove10), (EN.Certificate.SharedKeys.v26108, maskMove11), (EN.Certificate.SharedKeys.v26219, maskMove12), (EN.Certificate.SharedKeys.v26283, maskMove13), (EN.Certificate.SharedKeys.v26328, maskMove14), (EN.Certificate.SharedKeys.v27054, maskMove15), (EN.Certificate.SharedKeys.v27132, maskMove16), (EN.Certificate.SharedKeys.v27468, maskMove17), (EN.Certificate.SharedKeys.v27559, maskMove18), (EN.Certificate.SharedKeys.v27785, maskMove19), (EN.Certificate.SharedKeys.v27872, maskMove20), (EN.Certificate.SharedKeys.v28535, maskMove21), (EN.Certificate.SharedKeys.v28601, maskMove22), (EN.Certificate.SharedKeys.v29205, maskMove23), (EN.Certificate.SharedKeys.v29283, maskMove24), (EN.Certificate.SharedKeys.v29701, maskMove25), (EN.Certificate.SharedKeys.v29767, maskMove26), (EN.Certificate.SharedKeys.v29906, maskMove27), (EN.Certificate.SharedKeys.v29952, maskMove28), (EN.Certificate.SharedKeys.v29989, maskMove29), (EN.Certificate.SharedKeys.v30032, maskMove30), (EN.Certificate.SharedKeys.v30119, maskMove31), (EN.Certificate.SharedKeys.v30210, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-938755) 33554432, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05506, maskMove0), (EN.Certificate.SharedKeys.v18084, maskMove33), (EN.Certificate.SharedKeys.v18299, maskMove34), (EN.Certificate.SharedKeys.v22227, maskMove35), (EN.Certificate.SharedKeys.v22397, maskMove36), (EN.Certificate.SharedKeys.v19099, maskMove37), (EN.Certificate.SharedKeys.v19260, maskMove38), (EN.Certificate.SharedKeys.v22956, maskMove39), (EN.Certificate.SharedKeys.v23078, maskMove40), (EN.Certificate.SharedKeys.v25648, maskMove9), (EN.Certificate.SharedKeys.v25698, maskMove10), (EN.Certificate.SharedKeys.v26108, maskMove11), (EN.Certificate.SharedKeys.v26219, maskMove12), (EN.Certificate.SharedKeys.v26283, maskMove13), (EN.Certificate.SharedKeys.v26328, maskMove14), (EN.Certificate.SharedKeys.v27054, maskMove15), (EN.Certificate.SharedKeys.v27132, maskMove16), (EN.Certificate.SharedKeys.v27611, maskMove41), (EN.Certificate.SharedKeys.v27646, maskMove42), (EN.Certificate.SharedKeys.v28655, maskMove43), (EN.Certificate.SharedKeys.v28721, maskMove44), (EN.Certificate.SharedKeys.v27935, maskMove45), (EN.Certificate.SharedKeys.v27977, maskMove46), (EN.Certificate.SharedKeys.v29348, maskMove47), (EN.Certificate.SharedKeys.v29426, maskMove48), (EN.Certificate.SharedKeys.v29701, maskMove25), (EN.Certificate.SharedKeys.v29767, maskMove26), (EN.Certificate.SharedKeys.v29906, maskMove27), (EN.Certificate.SharedKeys.v29952, maskMove28), (EN.Certificate.SharedKeys.v29989, maskMove29), (EN.Certificate.SharedKeys.v30032, maskMove30), (EN.Certificate.SharedKeys.v30119, maskMove31), (EN.Certificate.SharedKeys.v30210, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (225959) 8388608, #[(⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05505, maskMove0), (EN.Certificate.SharedKeys.v24483, maskMove49), (EN.Certificate.SharedKeys.v24565, maskMove50), (EN.Certificate.SharedKeys.v24871, maskMove51), (EN.Certificate.SharedKeys.v24935, maskMove52), (EN.Certificate.SharedKeys.v24888, maskMove53), (EN.Certificate.SharedKeys.v24989, maskMove54), (EN.Certificate.SharedKeys.v27304, maskMove55), (EN.Certificate.SharedKeys.v27340, maskMove56), (EN.Certificate.SharedKeys.v27468, maskMove17), (EN.Certificate.SharedKeys.v27559, maskMove18), (EN.Certificate.SharedKeys.v27785, maskMove19), (EN.Certificate.SharedKeys.v27872, maskMove20), (EN.Certificate.SharedKeys.v28535, maskMove21), (EN.Certificate.SharedKeys.v28601, maskMove22), (EN.Certificate.SharedKeys.v29205, maskMove23), (EN.Certificate.SharedKeys.v29283, maskMove24), (EN.Certificate.SharedKeys.v27611, maskMove41), (EN.Certificate.SharedKeys.v27646, maskMove42), (EN.Certificate.SharedKeys.v28655, maskMove43), (EN.Certificate.SharedKeys.v28721, maskMove44), (EN.Certificate.SharedKeys.v27935, maskMove45), (EN.Certificate.SharedKeys.v27977, maskMove46), (EN.Certificate.SharedKeys.v29348, maskMove47), (EN.Certificate.SharedKeys.v29426, maskMove48), (EN.Certificate.SharedKeys.v29701, maskMove25), (EN.Certificate.SharedKeys.v29767, maskMove26), (EN.Certificate.SharedKeys.v29906, maskMove27), (EN.Certificate.SharedKeys.v29952, maskMove28), (EN.Certificate.SharedKeys.v29989, maskMove29), (EN.Certificate.SharedKeys.v30032, maskMove30), (EN.Certificate.SharedKeys.v30119, maskMove31), (EN.Certificate.SharedKeys.v30210, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (247981) 16777216, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05517, maskMove0), (EN.Certificate.SharedKeys.v16350, maskMove57), (EN.Certificate.SharedKeys.v17138, maskMove58), (EN.Certificate.SharedKeys.v17169, maskMove59), (EN.Certificate.SharedKeys.v18740, maskMove60), (EN.Certificate.SharedKeys.v18256, maskMove2), (EN.Certificate.SharedKeys.v19147, maskMove4), (EN.Certificate.SharedKeys.v22360, maskMove6), (EN.Certificate.SharedKeys.v23014, maskMove8), (EN.Certificate.SharedKeys.v18310, maskMove34), (EN.Certificate.SharedKeys.v22399, maskMove36), (EN.Certificate.SharedKeys.v19269, maskMove38), (EN.Certificate.SharedKeys.v23080, maskMove40), (EN.Certificate.SharedKeys.v25699, maskMove10), (EN.Certificate.SharedKeys.v26220, maskMove12), (EN.Certificate.SharedKeys.v26330, maskMove14), (EN.Certificate.SharedKeys.v27133, maskMove16), (EN.Certificate.SharedKeys.v24563, maskMove50), (EN.Certificate.SharedKeys.v24934, maskMove52), (EN.Certificate.SharedKeys.v24988, maskMove54), (EN.Certificate.SharedKeys.v27339, maskMove56), (EN.Certificate.SharedKeys.v27558, maskMove18), (EN.Certificate.SharedKeys.v27871, maskMove20), (EN.Certificate.SharedKeys.v28602, maskMove22), (EN.Certificate.SharedKeys.v29284, maskMove24), (EN.Certificate.SharedKeys.v27648, maskMove42), (EN.Certificate.SharedKeys.v28723, maskMove44), (EN.Certificate.SharedKeys.v27979, maskMove46), (EN.Certificate.SharedKeys.v29428, maskMove48), (EN.Certificate.SharedKeys.v29768, maskMove26), (EN.Certificate.SharedKeys.v29953, maskMove28), (EN.Certificate.SharedKeys.v30034, maskMove30), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-55185) 16777216, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05516, maskMove0), (EN.Certificate.SharedKeys.v16915, maskMove61), (EN.Certificate.SharedKeys.v17138, maskMove58), (EN.Certificate.SharedKeys.v18636, maskMove62), (EN.Certificate.SharedKeys.v18740, maskMove60), (EN.Certificate.SharedKeys.v18989, maskMove3), (EN.Certificate.SharedKeys.v19147, maskMove4), (EN.Certificate.SharedKeys.v22919, maskMove7), (EN.Certificate.SharedKeys.v23014, maskMove8), (EN.Certificate.SharedKeys.v22229, maskMove35), (EN.Certificate.SharedKeys.v22399, maskMove36), (EN.Certificate.SharedKeys.v22958, maskMove39), (EN.Certificate.SharedKeys.v23080, maskMove40), (EN.Certificate.SharedKeys.v26109, maskMove11), (EN.Certificate.SharedKeys.v26220, maskMove12), (EN.Certificate.SharedKeys.v27055, maskMove15), (EN.Certificate.SharedKeys.v27133, maskMove16), (EN.Certificate.SharedKeys.v24870, maskMove51), (EN.Certificate.SharedKeys.v24934, maskMove52), (EN.Certificate.SharedKeys.v27303, maskMove55), (EN.Certificate.SharedKeys.v27339, maskMove56), (EN.Certificate.SharedKeys.v27784, maskMove19), (EN.Certificate.SharedKeys.v27871, maskMove20), (EN.Certificate.SharedKeys.v29206, maskMove23), (EN.Certificate.SharedKeys.v29284, maskMove24), (EN.Certificate.SharedKeys.v28657, maskMove43), (EN.Certificate.SharedKeys.v28723, maskMove44), (EN.Certificate.SharedKeys.v29350, maskMove47), (EN.Certificate.SharedKeys.v29428, maskMove48), (EN.Certificate.SharedKeys.v29907, maskMove27), (EN.Certificate.SharedKeys.v29953, maskMove28), (EN.Certificate.SharedKeys.v30120, maskMove31), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2406459) 67108864, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05515, maskMove0), (EN.Certificate.SharedKeys.v16936, maskMove63), (EN.Certificate.SharedKeys.v17169, maskMove59), (EN.Certificate.SharedKeys.v18636, maskMove62), (EN.Certificate.SharedKeys.v18740, maskMove60), (EN.Certificate.SharedKeys.v22184, maskMove5), (EN.Certificate.SharedKeys.v22360, maskMove6), (EN.Certificate.SharedKeys.v22919, maskMove7), (EN.Certificate.SharedKeys.v23014, maskMove8), (EN.Certificate.SharedKeys.v19109, maskMove37), (EN.Certificate.SharedKeys.v19269, maskMove38), (EN.Certificate.SharedKeys.v22958, maskMove39), (EN.Certificate.SharedKeys.v23080, maskMove40), (EN.Certificate.SharedKeys.v26285, maskMove64), (EN.Certificate.SharedKeys.v26330, maskMove14), (EN.Certificate.SharedKeys.v27055, maskMove15), (EN.Certificate.SharedKeys.v27133, maskMove16), (EN.Certificate.SharedKeys.v24887, maskMove53), (EN.Certificate.SharedKeys.v24988, maskMove54), (EN.Certificate.SharedKeys.v27303, maskMove55), (EN.Certificate.SharedKeys.v27339, maskMove56), (EN.Certificate.SharedKeys.v28536, maskMove21), (EN.Certificate.SharedKeys.v28602, maskMove22), (EN.Certificate.SharedKeys.v29206, maskMove23), (EN.Certificate.SharedKeys.v29284, maskMove24), (EN.Certificate.SharedKeys.v27937, maskMove65), (EN.Certificate.SharedKeys.v27979, maskMove46), (EN.Certificate.SharedKeys.v29350, maskMove47), (EN.Certificate.SharedKeys.v29428, maskMove48), (EN.Certificate.SharedKeys.v29991, maskMove29), (EN.Certificate.SharedKeys.v30034, maskMove30), (EN.Certificate.SharedKeys.v30120, maskMove31), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (327197) 67108864, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05514, maskMove0), (EN.Certificate.SharedKeys.v18029, maskMove1), (EN.Certificate.SharedKeys.v18256, maskMove2), (EN.Certificate.SharedKeys.v18989, maskMove3), (EN.Certificate.SharedKeys.v19147, maskMove4), (EN.Certificate.SharedKeys.v22184, maskMove5), (EN.Certificate.SharedKeys.v22360, maskMove6), (EN.Certificate.SharedKeys.v22919, maskMove7), (EN.Certificate.SharedKeys.v23014, maskMove8), (EN.Certificate.SharedKeys.v25649, maskMove9), (EN.Certificate.SharedKeys.v25699, maskMove10), (EN.Certificate.SharedKeys.v26109, maskMove11), (EN.Certificate.SharedKeys.v26220, maskMove12), (EN.Certificate.SharedKeys.v26285, maskMove64), (EN.Certificate.SharedKeys.v26330, maskMove14), (EN.Certificate.SharedKeys.v27055, maskMove15), (EN.Certificate.SharedKeys.v27133, maskMove16), (EN.Certificate.SharedKeys.v27467, maskMove17), (EN.Certificate.SharedKeys.v27558, maskMove18), (EN.Certificate.SharedKeys.v27784, maskMove19), (EN.Certificate.SharedKeys.v27871, maskMove20), (EN.Certificate.SharedKeys.v28536, maskMove21), (EN.Certificate.SharedKeys.v28602, maskMove22), (EN.Certificate.SharedKeys.v29206, maskMove23), (EN.Certificate.SharedKeys.v29284, maskMove24), (EN.Certificate.SharedKeys.v29702, maskMove25), (EN.Certificate.SharedKeys.v29768, maskMove26), (EN.Certificate.SharedKeys.v29907, maskMove27), (EN.Certificate.SharedKeys.v29953, maskMove28), (EN.Certificate.SharedKeys.v29991, maskMove29), (EN.Certificate.SharedKeys.v30034, maskMove30), (EN.Certificate.SharedKeys.v30120, maskMove31), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-685935) 67108864, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05513, maskMove0), (EN.Certificate.SharedKeys.v18093, maskMove33), (EN.Certificate.SharedKeys.v18310, maskMove34), (EN.Certificate.SharedKeys.v22229, maskMove35), (EN.Certificate.SharedKeys.v22399, maskMove36), (EN.Certificate.SharedKeys.v19109, maskMove37), (EN.Certificate.SharedKeys.v19269, maskMove38), (EN.Certificate.SharedKeys.v22958, maskMove39), (EN.Certificate.SharedKeys.v23080, maskMove40), (EN.Certificate.SharedKeys.v25649, maskMove9), (EN.Certificate.SharedKeys.v25699, maskMove10), (EN.Certificate.SharedKeys.v26109, maskMove11), (EN.Certificate.SharedKeys.v26220, maskMove12), (EN.Certificate.SharedKeys.v26285, maskMove64), (EN.Certificate.SharedKeys.v26330, maskMove14), (EN.Certificate.SharedKeys.v27055, maskMove15), (EN.Certificate.SharedKeys.v27133, maskMove16), (EN.Certificate.SharedKeys.v27613, maskMove66), (EN.Certificate.SharedKeys.v27648, maskMove42), (EN.Certificate.SharedKeys.v28657, maskMove43), (EN.Certificate.SharedKeys.v28723, maskMove44), (EN.Certificate.SharedKeys.v27937, maskMove65), (EN.Certificate.SharedKeys.v27979, maskMove46), (EN.Certificate.SharedKeys.v29350, maskMove47), (EN.Certificate.SharedKeys.v29428, maskMove48), (EN.Certificate.SharedKeys.v29702, maskMove25), (EN.Certificate.SharedKeys.v29768, maskMove26), (EN.Certificate.SharedKeys.v29907, maskMove27), (EN.Certificate.SharedKeys.v29953, maskMove28), (EN.Certificate.SharedKeys.v29991, maskMove29), (EN.Certificate.SharedKeys.v30034, maskMove30), (EN.Certificate.SharedKeys.v30120, maskMove31), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2338979) 67108864, #[(⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05512, maskMove0), (EN.Certificate.SharedKeys.v24481, maskMove49), (EN.Certificate.SharedKeys.v24563, maskMove50), (EN.Certificate.SharedKeys.v24870, maskMove51), (EN.Certificate.SharedKeys.v24934, maskMove52), (EN.Certificate.SharedKeys.v24887, maskMove53), (EN.Certificate.SharedKeys.v24988, maskMove54), (EN.Certificate.SharedKeys.v27303, maskMove55), (EN.Certificate.SharedKeys.v27339, maskMove56), (EN.Certificate.SharedKeys.v27467, maskMove17), (EN.Certificate.SharedKeys.v27558, maskMove18), (EN.Certificate.SharedKeys.v27784, maskMove19), (EN.Certificate.SharedKeys.v27871, maskMove20), (EN.Certificate.SharedKeys.v28536, maskMove21), (EN.Certificate.SharedKeys.v28602, maskMove22), (EN.Certificate.SharedKeys.v29206, maskMove23), (EN.Certificate.SharedKeys.v29284, maskMove24), (EN.Certificate.SharedKeys.v27613, maskMove66), (EN.Certificate.SharedKeys.v27648, maskMove42), (EN.Certificate.SharedKeys.v28657, maskMove43), (EN.Certificate.SharedKeys.v28723, maskMove44), (EN.Certificate.SharedKeys.v27937, maskMove65), (EN.Certificate.SharedKeys.v27979, maskMove46), (EN.Certificate.SharedKeys.v29350, maskMove47), (EN.Certificate.SharedKeys.v29428, maskMove48), (EN.Certificate.SharedKeys.v29702, maskMove25), (EN.Certificate.SharedKeys.v29768, maskMove26), (EN.Certificate.SharedKeys.v29907, maskMove27), (EN.Certificate.SharedKeys.v29953, maskMove28), (EN.Certificate.SharedKeys.v29991, maskMove29), (EN.Certificate.SharedKeys.v30034, maskMove30), (EN.Certificate.SharedKeys.v30120, maskMove31), (EN.Certificate.SharedKeys.v30211, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2141873) 67108864, #[(⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02579, maskMove67), (EN.Certificate.SharedKeys.v05524, maskMove68), (EN.Certificate.SharedKeys.v07635, maskMove69), (EN.Certificate.SharedKeys.v09644, maskMove70), (EN.Certificate.SharedKeys.v10430, maskMove71), (EN.Certificate.SharedKeys.v07735, maskMove72), (EN.Certificate.SharedKeys.v10445, maskMove73), (EN.Certificate.SharedKeys.v12854, maskMove74), (EN.Certificate.SharedKeys.v13640, maskMove75), (EN.Certificate.SharedKeys.v09896, maskMove76), (EN.Certificate.SharedKeys.v13044, maskMove77), (EN.Certificate.SharedKeys.v13476, maskMove78), (EN.Certificate.SharedKeys.v13850, maskMove79), (EN.Certificate.SharedKeys.v11141, maskMove80), (EN.Certificate.SharedKeys.v13859, maskMove81), (EN.Certificate.SharedKeys.v14765, maskMove82), (EN.Certificate.SharedKeys.v15054, maskMove83)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-675335) 33554432, #[(⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02584, maskMove67), (EN.Certificate.SharedKeys.v05502, maskMove0), (EN.Certificate.SharedKeys.v07635, maskMove69), (EN.Certificate.SharedKeys.v07727, maskMove84), (EN.Certificate.SharedKeys.v10430, maskMove71), (EN.Certificate.SharedKeys.v09622, maskMove85), (EN.Certificate.SharedKeys.v10445, maskMove73), (EN.Certificate.SharedKeys.v12841, maskMove86), (EN.Certificate.SharedKeys.v13640, maskMove75), (EN.Certificate.SharedKeys.v09865, maskMove87), (EN.Certificate.SharedKeys.v13044, maskMove77), (EN.Certificate.SharedKeys.v11131, maskMove88), (EN.Certificate.SharedKeys.v13850, maskMove79), (EN.Certificate.SharedKeys.v13483, maskMove89), (EN.Certificate.SharedKeys.v13859, maskMove81), (EN.Certificate.SharedKeys.v14737, maskMove90), (EN.Certificate.SharedKeys.v15054, maskMove83)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-731839) 33554432, #[(⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02577, maskMove67), (EN.Certificate.SharedKeys.v06233, maskMove91), (EN.Certificate.SharedKeys.v09622, maskMove85), (EN.Certificate.SharedKeys.v07735, maskMove72), (EN.Certificate.SharedKeys.v10445, maskMove73), (EN.Certificate.SharedKeys.v12526, maskMove92), (EN.Certificate.SharedKeys.v12841, maskMove86), (EN.Certificate.SharedKeys.v12854, maskMove74), (EN.Certificate.SharedKeys.v13640, maskMove75), (EN.Certificate.SharedKeys.v10298, maskMove93), (EN.Certificate.SharedKeys.v13483, maskMove89), (EN.Certificate.SharedKeys.v11141, maskMove80), (EN.Certificate.SharedKeys.v13859, maskMove81), (EN.Certificate.SharedKeys.v14662, maskMove94), (EN.Certificate.SharedKeys.v14737, maskMove90), (EN.Certificate.SharedKeys.v14765, maskMove82), (EN.Certificate.SharedKeys.v15054, maskMove83)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2042645) 67108864, #[(⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02578, maskMove67), (EN.Certificate.SharedKeys.v06351, maskMove95), (EN.Certificate.SharedKeys.v07727, maskMove84), (EN.Certificate.SharedKeys.v09644, maskMove70), (EN.Certificate.SharedKeys.v10430, maskMove71), (EN.Certificate.SharedKeys.v12526, maskMove92), (EN.Certificate.SharedKeys.v12841, maskMove86), (EN.Certificate.SharedKeys.v12854, maskMove74), (EN.Certificate.SharedKeys.v13640, maskMove75), (EN.Certificate.SharedKeys.v10383, maskMove96), (EN.Certificate.SharedKeys.v11131, maskMove88), (EN.Certificate.SharedKeys.v13476, maskMove78), (EN.Certificate.SharedKeys.v13850, maskMove79), (EN.Certificate.SharedKeys.v14662, maskMove94), (EN.Certificate.SharedKeys.v14737, maskMove90), (EN.Certificate.SharedKeys.v14765, maskMove82), (EN.Certificate.SharedKeys.v15054, maskMove83)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (41753) 8388608, #[(⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02576, maskMove67), (EN.Certificate.SharedKeys.v08304, maskMove97), (EN.Certificate.SharedKeys.v09865, maskMove87), (EN.Certificate.SharedKeys.v09896, maskMove76), (EN.Certificate.SharedKeys.v13044, maskMove77), (EN.Certificate.SharedKeys.v10383, maskMove96), (EN.Certificate.SharedKeys.v11131, maskMove88), (EN.Certificate.SharedKeys.v13476, maskMove78), (EN.Certificate.SharedKeys.v13850, maskMove79), (EN.Certificate.SharedKeys.v10298, maskMove93), (EN.Certificate.SharedKeys.v13483, maskMove89), (EN.Certificate.SharedKeys.v11141, maskMove80), (EN.Certificate.SharedKeys.v13859, maskMove81), (EN.Certificate.SharedKeys.v14662, maskMove94), (EN.Certificate.SharedKeys.v14737, maskMove90), (EN.Certificate.SharedKeys.v14765, maskMove82), (EN.Certificate.SharedKeys.v15054, maskMove83)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (241473) 8388608, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05524, maskMove0), (EN.Certificate.SharedKeys.v16351, maskMove57), (EN.Certificate.SharedKeys.v17139, maskMove58), (EN.Certificate.SharedKeys.v17170, maskMove59), (EN.Certificate.SharedKeys.v18741, maskMove60), (EN.Certificate.SharedKeys.v18257, maskMove2), (EN.Certificate.SharedKeys.v19149, maskMove4), (EN.Certificate.SharedKeys.v22361, maskMove6), (EN.Certificate.SharedKeys.v23016, maskMove8), (EN.Certificate.SharedKeys.v18313, maskMove34), (EN.Certificate.SharedKeys.v22400, maskMove36), (EN.Certificate.SharedKeys.v19270, maskMove38), (EN.Certificate.SharedKeys.v23081, maskMove40), (EN.Certificate.SharedKeys.v25701, maskMove10), (EN.Certificate.SharedKeys.v26222, maskMove12), (EN.Certificate.SharedKeys.v26334, maskMove14), (EN.Certificate.SharedKeys.v27138, maskMove16), (EN.Certificate.SharedKeys.v24566, maskMove50), (EN.Certificate.SharedKeys.v24937, maskMove52), (EN.Certificate.SharedKeys.v24991, maskMove54), (EN.Certificate.SharedKeys.v27342, maskMove56), (EN.Certificate.SharedKeys.v27560, maskMove18), (EN.Certificate.SharedKeys.v27874, maskMove20), (EN.Certificate.SharedKeys.v28606, maskMove22), (EN.Certificate.SharedKeys.v29289, maskMove24), (EN.Certificate.SharedKeys.v27651, maskMove42), (EN.Certificate.SharedKeys.v28727, maskMove44), (EN.Certificate.SharedKeys.v27983, maskMove46), (EN.Certificate.SharedKeys.v29433, maskMove48), (EN.Certificate.SharedKeys.v29772, maskMove26), (EN.Certificate.SharedKeys.v29958, maskMove28), (EN.Certificate.SharedKeys.v30039, maskMove30), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1760009) 67108864, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05523, maskMove0), (EN.Certificate.SharedKeys.v16913, maskMove98), (EN.Certificate.SharedKeys.v17139, maskMove58), (EN.Certificate.SharedKeys.v18637, maskMove62), (EN.Certificate.SharedKeys.v18741, maskMove60), (EN.Certificate.SharedKeys.v18990, maskMove3), (EN.Certificate.SharedKeys.v19149, maskMove4), (EN.Certificate.SharedKeys.v22920, maskMove7), (EN.Certificate.SharedKeys.v23016, maskMove8), (EN.Certificate.SharedKeys.v22230, maskMove35), (EN.Certificate.SharedKeys.v22400, maskMove36), (EN.Certificate.SharedKeys.v22959, maskMove39), (EN.Certificate.SharedKeys.v23081, maskMove40), (EN.Certificate.SharedKeys.v26111, maskMove11), (EN.Certificate.SharedKeys.v26222, maskMove12), (EN.Certificate.SharedKeys.v27060, maskMove15), (EN.Certificate.SharedKeys.v27138, maskMove16), (EN.Certificate.SharedKeys.v24870, maskMove99), (EN.Certificate.SharedKeys.v24937, maskMove52), (EN.Certificate.SharedKeys.v27305, maskMove55), (EN.Certificate.SharedKeys.v27342, maskMove56), (EN.Certificate.SharedKeys.v27784, maskMove100), (EN.Certificate.SharedKeys.v27874, maskMove20), (EN.Certificate.SharedKeys.v29211, maskMove23), (EN.Certificate.SharedKeys.v29289, maskMove24), (EN.Certificate.SharedKeys.v28661, maskMove43), (EN.Certificate.SharedKeys.v28727, maskMove44), (EN.Certificate.SharedKeys.v29355, maskMove47), (EN.Certificate.SharedKeys.v29433, maskMove48), (EN.Certificate.SharedKeys.v29912, maskMove27), (EN.Certificate.SharedKeys.v29958, maskMove28), (EN.Certificate.SharedKeys.v30121, maskMove31), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05840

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
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-434783) 67108864, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05522, maskMove0), (EN.Certificate.SharedKeys.v16937, maskMove1), (EN.Certificate.SharedKeys.v17170, maskMove2), (EN.Certificate.SharedKeys.v18637, maskMove3), (EN.Certificate.SharedKeys.v18741, maskMove4), (EN.Certificate.SharedKeys.v22185, maskMove5), (EN.Certificate.SharedKeys.v22361, maskMove6), (EN.Certificate.SharedKeys.v22920, maskMove7), (EN.Certificate.SharedKeys.v23016, maskMove8), (EN.Certificate.SharedKeys.v19110, maskMove9), (EN.Certificate.SharedKeys.v19270, maskMove10), (EN.Certificate.SharedKeys.v22959, maskMove11), (EN.Certificate.SharedKeys.v23081, maskMove12), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v26334, maskMove14), (EN.Certificate.SharedKeys.v27060, maskMove15), (EN.Certificate.SharedKeys.v27138, maskMove16), (EN.Certificate.SharedKeys.v24890, maskMove17), (EN.Certificate.SharedKeys.v24991, maskMove18), (EN.Certificate.SharedKeys.v27305, maskMove19), (EN.Certificate.SharedKeys.v27342, maskMove20), (EN.Certificate.SharedKeys.v28540, maskMove21), (EN.Certificate.SharedKeys.v28606, maskMove22), (EN.Certificate.SharedKeys.v29211, maskMove23), (EN.Certificate.SharedKeys.v29289, maskMove24), (EN.Certificate.SharedKeys.v27941, maskMove25), (EN.Certificate.SharedKeys.v27983, maskMove26), (EN.Certificate.SharedKeys.v29355, maskMove27), (EN.Certificate.SharedKeys.v29433, maskMove28), (EN.Certificate.SharedKeys.v29996, maskMove29), (EN.Certificate.SharedKeys.v30039, maskMove30), (EN.Certificate.SharedKeys.v30121, maskMove31), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1900985) 67108864, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05521, maskMove0), (EN.Certificate.SharedKeys.v18032, maskMove33), (EN.Certificate.SharedKeys.v18257, maskMove34), (EN.Certificate.SharedKeys.v18990, maskMove35), (EN.Certificate.SharedKeys.v19149, maskMove36), (EN.Certificate.SharedKeys.v22185, maskMove5), (EN.Certificate.SharedKeys.v22361, maskMove6), (EN.Certificate.SharedKeys.v22920, maskMove7), (EN.Certificate.SharedKeys.v23016, maskMove8), (EN.Certificate.SharedKeys.v25653, maskMove37), (EN.Certificate.SharedKeys.v25701, maskMove38), (EN.Certificate.SharedKeys.v26111, maskMove39), (EN.Certificate.SharedKeys.v26222, maskMove40), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v26334, maskMove14), (EN.Certificate.SharedKeys.v27060, maskMove15), (EN.Certificate.SharedKeys.v27138, maskMove16), (EN.Certificate.SharedKeys.v27469, maskMove41), (EN.Certificate.SharedKeys.v27560, maskMove42), (EN.Certificate.SharedKeys.v27784, maskMove43), (EN.Certificate.SharedKeys.v27874, maskMove44), (EN.Certificate.SharedKeys.v28540, maskMove21), (EN.Certificate.SharedKeys.v28606, maskMove22), (EN.Certificate.SharedKeys.v29211, maskMove23), (EN.Certificate.SharedKeys.v29289, maskMove24), (EN.Certificate.SharedKeys.v29706, maskMove45), (EN.Certificate.SharedKeys.v29772, maskMove46), (EN.Certificate.SharedKeys.v29912, maskMove47), (EN.Certificate.SharedKeys.v29958, maskMove48), (EN.Certificate.SharedKeys.v29996, maskMove29), (EN.Certificate.SharedKeys.v30039, maskMove30), (EN.Certificate.SharedKeys.v30121, maskMove31), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1831281) 33554432, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05520, maskMove0), (EN.Certificate.SharedKeys.v18096, maskMove49), (EN.Certificate.SharedKeys.v18313, maskMove50), (EN.Certificate.SharedKeys.v22230, maskMove51), (EN.Certificate.SharedKeys.v22400, maskMove52), (EN.Certificate.SharedKeys.v19110, maskMove9), (EN.Certificate.SharedKeys.v19270, maskMove10), (EN.Certificate.SharedKeys.v22959, maskMove11), (EN.Certificate.SharedKeys.v23081, maskMove12), (EN.Certificate.SharedKeys.v25653, maskMove37), (EN.Certificate.SharedKeys.v25701, maskMove38), (EN.Certificate.SharedKeys.v26111, maskMove39), (EN.Certificate.SharedKeys.v26222, maskMove40), (EN.Certificate.SharedKeys.v26289, maskMove13), (EN.Certificate.SharedKeys.v26334, maskMove14), (EN.Certificate.SharedKeys.v27060, maskMove15), (EN.Certificate.SharedKeys.v27138, maskMove16), (EN.Certificate.SharedKeys.v27616, maskMove53), (EN.Certificate.SharedKeys.v27651, maskMove54), (EN.Certificate.SharedKeys.v28661, maskMove55), (EN.Certificate.SharedKeys.v28727, maskMove56), (EN.Certificate.SharedKeys.v27941, maskMove25), (EN.Certificate.SharedKeys.v27983, maskMove26), (EN.Certificate.SharedKeys.v29355, maskMove27), (EN.Certificate.SharedKeys.v29433, maskMove28), (EN.Certificate.SharedKeys.v29706, maskMove45), (EN.Certificate.SharedKeys.v29772, maskMove46), (EN.Certificate.SharedKeys.v29912, maskMove47), (EN.Certificate.SharedKeys.v29958, maskMove48), (EN.Certificate.SharedKeys.v29996, maskMove29), (EN.Certificate.SharedKeys.v30039, maskMove30), (EN.Certificate.SharedKeys.v30121, maskMove31), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-381757) 33554432, #[(⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05519, maskMove0), (EN.Certificate.SharedKeys.v24484, maskMove57), (EN.Certificate.SharedKeys.v24566, maskMove58), (EN.Certificate.SharedKeys.v24870, maskMove59), (EN.Certificate.SharedKeys.v24937, maskMove60), (EN.Certificate.SharedKeys.v24890, maskMove17), (EN.Certificate.SharedKeys.v24991, maskMove18), (EN.Certificate.SharedKeys.v27305, maskMove19), (EN.Certificate.SharedKeys.v27342, maskMove20), (EN.Certificate.SharedKeys.v27469, maskMove41), (EN.Certificate.SharedKeys.v27560, maskMove42), (EN.Certificate.SharedKeys.v27784, maskMove43), (EN.Certificate.SharedKeys.v27874, maskMove44), (EN.Certificate.SharedKeys.v28540, maskMove21), (EN.Certificate.SharedKeys.v28606, maskMove22), (EN.Certificate.SharedKeys.v29211, maskMove23), (EN.Certificate.SharedKeys.v29289, maskMove24), (EN.Certificate.SharedKeys.v27616, maskMove53), (EN.Certificate.SharedKeys.v27651, maskMove54), (EN.Certificate.SharedKeys.v28661, maskMove55), (EN.Certificate.SharedKeys.v28727, maskMove56), (EN.Certificate.SharedKeys.v27941, maskMove25), (EN.Certificate.SharedKeys.v27983, maskMove26), (EN.Certificate.SharedKeys.v29355, maskMove27), (EN.Certificate.SharedKeys.v29433, maskMove28), (EN.Certificate.SharedKeys.v29706, maskMove45), (EN.Certificate.SharedKeys.v29772, maskMove46), (EN.Certificate.SharedKeys.v29912, maskMove47), (EN.Certificate.SharedKeys.v29958, maskMove48), (EN.Certificate.SharedKeys.v29996, maskMove29), (EN.Certificate.SharedKeys.v30039, maskMove30), (EN.Certificate.SharedKeys.v30121, maskMove31), (EN.Certificate.SharedKeys.v30212, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (159125) 67108864, #[(⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02600, maskMove61), (EN.Certificate.SharedKeys.v05531, maskMove62), (EN.Certificate.SharedKeys.v07642, maskMove63), (EN.Certificate.SharedKeys.v09651, maskMove64), (EN.Certificate.SharedKeys.v10437, maskMove65), (EN.Certificate.SharedKeys.v07748, maskMove66), (EN.Certificate.SharedKeys.v10459, maskMove67), (EN.Certificate.SharedKeys.v12860, maskMove68), (EN.Certificate.SharedKeys.v13647, maskMove69), (EN.Certificate.SharedKeys.v09882, maskMove70), (EN.Certificate.SharedKeys.v13038, maskMove71), (EN.Certificate.SharedKeys.v13469, maskMove72), (EN.Certificate.SharedKeys.v13843, maskMove73), (EN.Certificate.SharedKeys.v11162, maskMove74), (EN.Certificate.SharedKeys.v13887, maskMove75), (EN.Certificate.SharedKeys.v14779, maskMove76), (EN.Certificate.SharedKeys.v15061, maskMove77)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1435447) 33554432, #[(⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02605, maskMove61), (EN.Certificate.SharedKeys.v05509, maskMove0), (EN.Certificate.SharedKeys.v07642, maskMove63), (EN.Certificate.SharedKeys.v07720, maskMove78), (EN.Certificate.SharedKeys.v10437, maskMove65), (EN.Certificate.SharedKeys.v09636, maskMove79), (EN.Certificate.SharedKeys.v10459, maskMove67), (EN.Certificate.SharedKeys.v12847, maskMove80), (EN.Certificate.SharedKeys.v13647, maskMove69), (EN.Certificate.SharedKeys.v09809, maskMove81), (EN.Certificate.SharedKeys.v13038, maskMove71), (EN.Certificate.SharedKeys.v11085, maskMove82), (EN.Certificate.SharedKeys.v13843, maskMove73), (EN.Certificate.SharedKeys.v13511, maskMove83), (EN.Certificate.SharedKeys.v13887, maskMove75), (EN.Certificate.SharedKeys.v14730, maskMove84), (EN.Certificate.SharedKeys.v15061, maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (274163) 33554432, #[(⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02598, maskMove61), (EN.Certificate.SharedKeys.v06359, maskMove85), (EN.Certificate.SharedKeys.v09636, maskMove79), (EN.Certificate.SharedKeys.v07748, maskMove66), (EN.Certificate.SharedKeys.v10459, maskMove67), (EN.Certificate.SharedKeys.v12533, maskMove86), (EN.Certificate.SharedKeys.v12847, maskMove80), (EN.Certificate.SharedKeys.v12860, maskMove68), (EN.Certificate.SharedKeys.v13647, maskMove69), (EN.Certificate.SharedKeys.v10390, maskMove87), (EN.Certificate.SharedKeys.v13511, maskMove83), (EN.Certificate.SharedKeys.v11162, maskMove74), (EN.Certificate.SharedKeys.v13887, maskMove75), (EN.Certificate.SharedKeys.v14656, maskMove88), (EN.Certificate.SharedKeys.v14730, maskMove84), (EN.Certificate.SharedKeys.v14779, maskMove76), (EN.Certificate.SharedKeys.v15061, maskMove77)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (341165) 67108864, #[(⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02599, maskMove61), (EN.Certificate.SharedKeys.v06344, maskMove89), (EN.Certificate.SharedKeys.v07720, maskMove78), (EN.Certificate.SharedKeys.v09651, maskMove64), (EN.Certificate.SharedKeys.v10437, maskMove65), (EN.Certificate.SharedKeys.v12533, maskMove86), (EN.Certificate.SharedKeys.v12847, maskMove80), (EN.Certificate.SharedKeys.v12860, maskMove68), (EN.Certificate.SharedKeys.v13647, maskMove69), (EN.Certificate.SharedKeys.v10362, maskMove90), (EN.Certificate.SharedKeys.v11085, maskMove82), (EN.Certificate.SharedKeys.v13469, maskMove72), (EN.Certificate.SharedKeys.v13843, maskMove73), (EN.Certificate.SharedKeys.v14656, maskMove88), (EN.Certificate.SharedKeys.v14730, maskMove84), (EN.Certificate.SharedKeys.v14779, maskMove76), (EN.Certificate.SharedKeys.v15061, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (156271) 67108864, #[(⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02597, maskMove61), (EN.Certificate.SharedKeys.v08249, maskMove91), (EN.Certificate.SharedKeys.v09809, maskMove81), (EN.Certificate.SharedKeys.v09882, maskMove70), (EN.Certificate.SharedKeys.v13038, maskMove71), (EN.Certificate.SharedKeys.v10362, maskMove90), (EN.Certificate.SharedKeys.v11085, maskMove82), (EN.Certificate.SharedKeys.v13469, maskMove72), (EN.Certificate.SharedKeys.v13843, maskMove73), (EN.Certificate.SharedKeys.v10390, maskMove87), (EN.Certificate.SharedKeys.v13511, maskMove83), (EN.Certificate.SharedKeys.v11162, maskMove74), (EN.Certificate.SharedKeys.v13887, maskMove75), (EN.Certificate.SharedKeys.v14656, maskMove88), (EN.Certificate.SharedKeys.v14730, maskMove84), (EN.Certificate.SharedKeys.v14779, maskMove76), (EN.Certificate.SharedKeys.v15061, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-585795) 67108864, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05531, maskMove0), (EN.Certificate.SharedKeys.v16352, maskMove92), (EN.Certificate.SharedKeys.v17140, maskMove93), (EN.Certificate.SharedKeys.v17172, maskMove2), (EN.Certificate.SharedKeys.v18743, maskMove4), (EN.Certificate.SharedKeys.v18258, maskMove34), (EN.Certificate.SharedKeys.v19150, maskMove36), (EN.Certificate.SharedKeys.v22362, maskMove6), (EN.Certificate.SharedKeys.v23017, maskMove8), (EN.Certificate.SharedKeys.v18311, maskMove50), (EN.Certificate.SharedKeys.v22402, maskMove52), (EN.Certificate.SharedKeys.v19273, maskMove10), (EN.Certificate.SharedKeys.v23085, maskMove12), (EN.Certificate.SharedKeys.v25700, maskMove38), (EN.Certificate.SharedKeys.v26223, maskMove40), (EN.Certificate.SharedKeys.v26336, maskMove14), (EN.Certificate.SharedKeys.v27139, maskMove16), (EN.Certificate.SharedKeys.v24567, maskMove58), (EN.Certificate.SharedKeys.v24938, maskMove60), (EN.Certificate.SharedKeys.v24994, maskMove18), (EN.Certificate.SharedKeys.v27343, maskMove20), (EN.Certificate.SharedKeys.v27561, maskMove42), (EN.Certificate.SharedKeys.v27875, maskMove44), (EN.Certificate.SharedKeys.v28607, maskMove22), (EN.Certificate.SharedKeys.v29290, maskMove24), (EN.Certificate.SharedKeys.v27653, maskMove54), (EN.Certificate.SharedKeys.v28729, maskMove56), (EN.Certificate.SharedKeys.v27985, maskMove26), (EN.Certificate.SharedKeys.v29435, maskMove28), (EN.Certificate.SharedKeys.v29773, maskMove46), (EN.Certificate.SharedKeys.v29959, maskMove48), (EN.Certificate.SharedKeys.v30041, maskMove30), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (258563) 8388608, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05530, maskMove0), (EN.Certificate.SharedKeys.v16914, maskMove94), (EN.Certificate.SharedKeys.v17140, maskMove93), (EN.Certificate.SharedKeys.v18639, maskMove3), (EN.Certificate.SharedKeys.v18743, maskMove4), (EN.Certificate.SharedKeys.v18991, maskMove35), (EN.Certificate.SharedKeys.v19150, maskMove36), (EN.Certificate.SharedKeys.v22921, maskMove7), (EN.Certificate.SharedKeys.v23017, maskMove8), (EN.Certificate.SharedKeys.v22232, maskMove51), (EN.Certificate.SharedKeys.v22402, maskMove52), (EN.Certificate.SharedKeys.v22963, maskMove11), (EN.Certificate.SharedKeys.v23085, maskMove12), (EN.Certificate.SharedKeys.v26112, maskMove39), (EN.Certificate.SharedKeys.v26223, maskMove40), (EN.Certificate.SharedKeys.v27061, maskMove15), (EN.Certificate.SharedKeys.v27139, maskMove16), (EN.Certificate.SharedKeys.v24871, maskMove59), (EN.Certificate.SharedKeys.v24938, maskMove60), (EN.Certificate.SharedKeys.v27306, maskMove19), (EN.Certificate.SharedKeys.v27343, maskMove20), (EN.Certificate.SharedKeys.v27785, maskMove43), (EN.Certificate.SharedKeys.v27875, maskMove44), (EN.Certificate.SharedKeys.v29212, maskMove23), (EN.Certificate.SharedKeys.v29290, maskMove24), (EN.Certificate.SharedKeys.v28663, maskMove55), (EN.Certificate.SharedKeys.v28729, maskMove56), (EN.Certificate.SharedKeys.v29357, maskMove27), (EN.Certificate.SharedKeys.v29435, maskMove28), (EN.Certificate.SharedKeys.v29913, maskMove47), (EN.Certificate.SharedKeys.v29959, maskMove48), (EN.Certificate.SharedKeys.v30122, maskMove31), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (220459) 16777216, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05529, maskMove0), (EN.Certificate.SharedKeys.v16940, maskMove1), (EN.Certificate.SharedKeys.v17172, maskMove2), (EN.Certificate.SharedKeys.v18639, maskMove3), (EN.Certificate.SharedKeys.v18743, maskMove4), (EN.Certificate.SharedKeys.v22186, maskMove5), (EN.Certificate.SharedKeys.v22362, maskMove6), (EN.Certificate.SharedKeys.v22921, maskMove7), (EN.Certificate.SharedKeys.v23017, maskMove8), (EN.Certificate.SharedKeys.v19113, maskMove9), (EN.Certificate.SharedKeys.v19273, maskMove10), (EN.Certificate.SharedKeys.v22963, maskMove11), (EN.Certificate.SharedKeys.v23085, maskMove12), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26336, maskMove14), (EN.Certificate.SharedKeys.v27061, maskMove15), (EN.Certificate.SharedKeys.v27139, maskMove16), (EN.Certificate.SharedKeys.v24893, maskMove17), (EN.Certificate.SharedKeys.v24994, maskMove18), (EN.Certificate.SharedKeys.v27306, maskMove19), (EN.Certificate.SharedKeys.v27343, maskMove20), (EN.Certificate.SharedKeys.v28541, maskMove21), (EN.Certificate.SharedKeys.v28607, maskMove22), (EN.Certificate.SharedKeys.v29212, maskMove23), (EN.Certificate.SharedKeys.v29290, maskMove24), (EN.Certificate.SharedKeys.v27943, maskMove25), (EN.Certificate.SharedKeys.v27985, maskMove26), (EN.Certificate.SharedKeys.v29357, maskMove27), (EN.Certificate.SharedKeys.v29435, maskMove28), (EN.Certificate.SharedKeys.v29998, maskMove29), (EN.Certificate.SharedKeys.v30041, maskMove30), (EN.Certificate.SharedKeys.v30122, maskMove31), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1477497) 67108864, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05528, maskMove0), (EN.Certificate.SharedKeys.v18033, maskMove33), (EN.Certificate.SharedKeys.v18258, maskMove34), (EN.Certificate.SharedKeys.v18991, maskMove35), (EN.Certificate.SharedKeys.v19150, maskMove36), (EN.Certificate.SharedKeys.v22186, maskMove5), (EN.Certificate.SharedKeys.v22362, maskMove6), (EN.Certificate.SharedKeys.v22921, maskMove7), (EN.Certificate.SharedKeys.v23017, maskMove8), (EN.Certificate.SharedKeys.v25652, maskMove37), (EN.Certificate.SharedKeys.v25700, maskMove38), (EN.Certificate.SharedKeys.v26112, maskMove39), (EN.Certificate.SharedKeys.v26223, maskMove40), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26336, maskMove14), (EN.Certificate.SharedKeys.v27061, maskMove15), (EN.Certificate.SharedKeys.v27139, maskMove16), (EN.Certificate.SharedKeys.v27470, maskMove41), (EN.Certificate.SharedKeys.v27561, maskMove42), (EN.Certificate.SharedKeys.v27785, maskMove43), (EN.Certificate.SharedKeys.v27875, maskMove44), (EN.Certificate.SharedKeys.v28541, maskMove21), (EN.Certificate.SharedKeys.v28607, maskMove22), (EN.Certificate.SharedKeys.v29212, maskMove23), (EN.Certificate.SharedKeys.v29290, maskMove24), (EN.Certificate.SharedKeys.v29707, maskMove45), (EN.Certificate.SharedKeys.v29773, maskMove46), (EN.Certificate.SharedKeys.v29913, maskMove47), (EN.Certificate.SharedKeys.v29959, maskMove48), (EN.Certificate.SharedKeys.v29998, maskMove29), (EN.Certificate.SharedKeys.v30041, maskMove30), (EN.Certificate.SharedKeys.v30122, maskMove31), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3651001) 67108864, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05527, maskMove0), (EN.Certificate.SharedKeys.v18094, maskMove49), (EN.Certificate.SharedKeys.v18311, maskMove50), (EN.Certificate.SharedKeys.v22232, maskMove51), (EN.Certificate.SharedKeys.v22402, maskMove52), (EN.Certificate.SharedKeys.v19113, maskMove9), (EN.Certificate.SharedKeys.v19273, maskMove10), (EN.Certificate.SharedKeys.v22963, maskMove11), (EN.Certificate.SharedKeys.v23085, maskMove12), (EN.Certificate.SharedKeys.v25652, maskMove37), (EN.Certificate.SharedKeys.v25700, maskMove38), (EN.Certificate.SharedKeys.v26112, maskMove39), (EN.Certificate.SharedKeys.v26223, maskMove40), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26336, maskMove14), (EN.Certificate.SharedKeys.v27061, maskMove15), (EN.Certificate.SharedKeys.v27139, maskMove16), (EN.Certificate.SharedKeys.v27618, maskMove53), (EN.Certificate.SharedKeys.v27653, maskMove54), (EN.Certificate.SharedKeys.v28663, maskMove55), (EN.Certificate.SharedKeys.v28729, maskMove56), (EN.Certificate.SharedKeys.v27943, maskMove25), (EN.Certificate.SharedKeys.v27985, maskMove26), (EN.Certificate.SharedKeys.v29357, maskMove27), (EN.Certificate.SharedKeys.v29435, maskMove28), (EN.Certificate.SharedKeys.v29707, maskMove45), (EN.Certificate.SharedKeys.v29773, maskMove46), (EN.Certificate.SharedKeys.v29913, maskMove47), (EN.Certificate.SharedKeys.v29959, maskMove48), (EN.Certificate.SharedKeys.v29998, maskMove29), (EN.Certificate.SharedKeys.v30041, maskMove30), (EN.Certificate.SharedKeys.v30122, maskMove31), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2035181) 67108864, #[(⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05526, maskMove0), (EN.Certificate.SharedKeys.v24485, maskMove57), (EN.Certificate.SharedKeys.v24567, maskMove58), (EN.Certificate.SharedKeys.v24871, maskMove59), (EN.Certificate.SharedKeys.v24938, maskMove60), (EN.Certificate.SharedKeys.v24893, maskMove17), (EN.Certificate.SharedKeys.v24994, maskMove18), (EN.Certificate.SharedKeys.v27306, maskMove19), (EN.Certificate.SharedKeys.v27343, maskMove20), (EN.Certificate.SharedKeys.v27470, maskMove41), (EN.Certificate.SharedKeys.v27561, maskMove42), (EN.Certificate.SharedKeys.v27785, maskMove43), (EN.Certificate.SharedKeys.v27875, maskMove44), (EN.Certificate.SharedKeys.v28541, maskMove21), (EN.Certificate.SharedKeys.v28607, maskMove22), (EN.Certificate.SharedKeys.v29212, maskMove23), (EN.Certificate.SharedKeys.v29290, maskMove24), (EN.Certificate.SharedKeys.v27618, maskMove53), (EN.Certificate.SharedKeys.v27653, maskMove54), (EN.Certificate.SharedKeys.v28663, maskMove55), (EN.Certificate.SharedKeys.v28729, maskMove56), (EN.Certificate.SharedKeys.v27943, maskMove25), (EN.Certificate.SharedKeys.v27985, maskMove26), (EN.Certificate.SharedKeys.v29357, maskMove27), (EN.Certificate.SharedKeys.v29435, maskMove28), (EN.Certificate.SharedKeys.v29707, maskMove45), (EN.Certificate.SharedKeys.v29773, maskMove46), (EN.Certificate.SharedKeys.v29913, maskMove47), (EN.Certificate.SharedKeys.v29959, maskMove48), (EN.Certificate.SharedKeys.v29998, maskMove29), (EN.Certificate.SharedKeys.v30041, maskMove30), (EN.Certificate.SharedKeys.v30122, maskMove31), (EN.Certificate.SharedKeys.v30213, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-987821) 33554432, #[(⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02618, maskMove61), (EN.Certificate.SharedKeys.v05538, maskMove62), (EN.Certificate.SharedKeys.v07647, maskMove63), (EN.Certificate.SharedKeys.v09658, maskMove64), (EN.Certificate.SharedKeys.v10472, maskMove65), (EN.Certificate.SharedKeys.v07742, maskMove66), (EN.Certificate.SharedKeys.v10473, maskMove67), (EN.Certificate.SharedKeys.v12867, maskMove68), (EN.Certificate.SharedKeys.v13660, maskMove69), (EN.Certificate.SharedKeys.v09903, maskMove70), (EN.Certificate.SharedKeys.v13050, maskMove71), (EN.Certificate.SharedKeys.v13495, maskMove72), (EN.Certificate.SharedKeys.v13871, maskMove73), (EN.Certificate.SharedKeys.v11155, maskMove74), (EN.Certificate.SharedKeys.v13873, maskMove75), (EN.Certificate.SharedKeys.v14772, maskMove76), (EN.Certificate.SharedKeys.v15067, maskMove77)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05856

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
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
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
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-304593) 8388608, #[(⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02619, maskMove0), (EN.Certificate.SharedKeys.v05537, maskMove1), (EN.Certificate.SharedKeys.v07647, maskMove2), (EN.Certificate.SharedKeys.v07740, maskMove3), (EN.Certificate.SharedKeys.v10472, maskMove4), (EN.Certificate.SharedKeys.v09657, maskMove5), (EN.Certificate.SharedKeys.v10473, maskMove6), (EN.Certificate.SharedKeys.v12866, maskMove7), (EN.Certificate.SharedKeys.v13660, maskMove8), (EN.Certificate.SharedKeys.v09900, maskMove9), (EN.Certificate.SharedKeys.v13050, maskMove10), (EN.Certificate.SharedKeys.v11152, maskMove11), (EN.Certificate.SharedKeys.v13871, maskMove12), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v13873, maskMove14), (EN.Certificate.SharedKeys.v14769, maskMove15), (EN.Certificate.SharedKeys.v15067, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1078959) 67108864, #[(⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02616, maskMove0), (EN.Certificate.SharedKeys.v06275, maskMove17), (EN.Certificate.SharedKeys.v09657, maskMove5), (EN.Certificate.SharedKeys.v07742, maskMove18), (EN.Certificate.SharedKeys.v10473, maskMove6), (EN.Certificate.SharedKeys.v12537, maskMove19), (EN.Certificate.SharedKeys.v12866, maskMove7), (EN.Certificate.SharedKeys.v12867, maskMove20), (EN.Certificate.SharedKeys.v13660, maskMove8), (EN.Certificate.SharedKeys.v10344, maskMove21), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v11155, maskMove22), (EN.Certificate.SharedKeys.v13873, maskMove14), (EN.Certificate.SharedKeys.v14676, maskMove23), (EN.Certificate.SharedKeys.v14769, maskMove15), (EN.Certificate.SharedKeys.v14772, maskMove24), (EN.Certificate.SharedKeys.v15067, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1208937) 67108864, #[(⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02617, maskMove0), (EN.Certificate.SharedKeys.v06274, maskMove25), (EN.Certificate.SharedKeys.v07740, maskMove3), (EN.Certificate.SharedKeys.v09658, maskMove26), (EN.Certificate.SharedKeys.v10472, maskMove4), (EN.Certificate.SharedKeys.v12537, maskMove19), (EN.Certificate.SharedKeys.v12866, maskMove7), (EN.Certificate.SharedKeys.v12867, maskMove20), (EN.Certificate.SharedKeys.v13660, maskMove8), (EN.Certificate.SharedKeys.v10343, maskMove27), (EN.Certificate.SharedKeys.v11152, maskMove11), (EN.Certificate.SharedKeys.v13495, maskMove28), (EN.Certificate.SharedKeys.v13871, maskMove12), (EN.Certificate.SharedKeys.v14676, maskMove23), (EN.Certificate.SharedKeys.v14769, maskMove15), (EN.Certificate.SharedKeys.v14772, maskMove24), (EN.Certificate.SharedKeys.v15067, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-325419) 33554432, #[(⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02615, maskMove0), (EN.Certificate.SharedKeys.v08311, maskMove29), (EN.Certificate.SharedKeys.v09900, maskMove9), (EN.Certificate.SharedKeys.v09903, maskMove30), (EN.Certificate.SharedKeys.v13050, maskMove10), (EN.Certificate.SharedKeys.v10343, maskMove27), (EN.Certificate.SharedKeys.v11152, maskMove11), (EN.Certificate.SharedKeys.v13495, maskMove28), (EN.Certificate.SharedKeys.v13871, maskMove12), (EN.Certificate.SharedKeys.v10344, maskMove21), (EN.Certificate.SharedKeys.v13497, maskMove13), (EN.Certificate.SharedKeys.v11155, maskMove22), (EN.Certificate.SharedKeys.v13873, maskMove14), (EN.Certificate.SharedKeys.v14676, maskMove23), (EN.Certificate.SharedKeys.v14769, maskMove15), (EN.Certificate.SharedKeys.v14772, maskMove24), (EN.Certificate.SharedKeys.v15067, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (55957) 67108864, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05538, maskMove1), (EN.Certificate.SharedKeys.v16353, maskMove31), (EN.Certificate.SharedKeys.v17141, maskMove32), (EN.Certificate.SharedKeys.v17171, maskMove33), (EN.Certificate.SharedKeys.v18745, maskMove34), (EN.Certificate.SharedKeys.v18259, maskMove35), (EN.Certificate.SharedKeys.v19152, maskMove36), (EN.Certificate.SharedKeys.v22363, maskMove37), (EN.Certificate.SharedKeys.v23020, maskMove38), (EN.Certificate.SharedKeys.v18314, maskMove39), (EN.Certificate.SharedKeys.v22401, maskMove40), (EN.Certificate.SharedKeys.v19272, maskMove41), (EN.Certificate.SharedKeys.v23083, maskMove42), (EN.Certificate.SharedKeys.v25703, maskMove43), (EN.Certificate.SharedKeys.v26226, maskMove44), (EN.Certificate.SharedKeys.v26335, maskMove45), (EN.Certificate.SharedKeys.v27140, maskMove46), (EN.Certificate.SharedKeys.v24568, maskMove47), (EN.Certificate.SharedKeys.v24940, maskMove48), (EN.Certificate.SharedKeys.v24993, maskMove49), (EN.Certificate.SharedKeys.v27346, maskMove50), (EN.Certificate.SharedKeys.v27564, maskMove51), (EN.Certificate.SharedKeys.v27878, maskMove52), (EN.Certificate.SharedKeys.v28608, maskMove53), (EN.Certificate.SharedKeys.v29291, maskMove54), (EN.Certificate.SharedKeys.v27652, maskMove55), (EN.Certificate.SharedKeys.v28728, maskMove56), (EN.Certificate.SharedKeys.v27984, maskMove57), (EN.Certificate.SharedKeys.v29434, maskMove58), (EN.Certificate.SharedKeys.v29774, maskMove59), (EN.Certificate.SharedKeys.v29960, maskMove60), (EN.Certificate.SharedKeys.v30040, maskMove61), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (5538573) 67108864, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05537, maskMove1), (EN.Certificate.SharedKeys.v16916, maskMove63), (EN.Certificate.SharedKeys.v17141, maskMove32), (EN.Certificate.SharedKeys.v18641, maskMove64), (EN.Certificate.SharedKeys.v18745, maskMove34), (EN.Certificate.SharedKeys.v18992, maskMove65), (EN.Certificate.SharedKeys.v19152, maskMove36), (EN.Certificate.SharedKeys.v22923, maskMove66), (EN.Certificate.SharedKeys.v23020, maskMove38), (EN.Certificate.SharedKeys.v22231, maskMove67), (EN.Certificate.SharedKeys.v22401, maskMove40), (EN.Certificate.SharedKeys.v22961, maskMove68), (EN.Certificate.SharedKeys.v23083, maskMove42), (EN.Certificate.SharedKeys.v26115, maskMove69), (EN.Certificate.SharedKeys.v26226, maskMove44), (EN.Certificate.SharedKeys.v27062, maskMove70), (EN.Certificate.SharedKeys.v27140, maskMove46), (EN.Certificate.SharedKeys.v24872, maskMove71), (EN.Certificate.SharedKeys.v24940, maskMove48), (EN.Certificate.SharedKeys.v27308, maskMove72), (EN.Certificate.SharedKeys.v27346, maskMove50), (EN.Certificate.SharedKeys.v27787, maskMove73), (EN.Certificate.SharedKeys.v27878, maskMove52), (EN.Certificate.SharedKeys.v29213, maskMove74), (EN.Certificate.SharedKeys.v29291, maskMove54), (EN.Certificate.SharedKeys.v28662, maskMove75), (EN.Certificate.SharedKeys.v28728, maskMove56), (EN.Certificate.SharedKeys.v29356, maskMove76), (EN.Certificate.SharedKeys.v29434, maskMove58), (EN.Certificate.SharedKeys.v29914, maskMove77), (EN.Certificate.SharedKeys.v29960, maskMove60), (EN.Certificate.SharedKeys.v30123, maskMove78), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (47267) 1048576, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05536, maskMove1), (EN.Certificate.SharedKeys.v16938, maskMove79), (EN.Certificate.SharedKeys.v17171, maskMove33), (EN.Certificate.SharedKeys.v18641, maskMove64), (EN.Certificate.SharedKeys.v18745, maskMove34), (EN.Certificate.SharedKeys.v22187, maskMove80), (EN.Certificate.SharedKeys.v22363, maskMove37), (EN.Certificate.SharedKeys.v22923, maskMove66), (EN.Certificate.SharedKeys.v23020, maskMove38), (EN.Certificate.SharedKeys.v19112, maskMove81), (EN.Certificate.SharedKeys.v19272, maskMove41), (EN.Certificate.SharedKeys.v22961, maskMove68), (EN.Certificate.SharedKeys.v23083, maskMove42), (EN.Certificate.SharedKeys.v26290, maskMove82), (EN.Certificate.SharedKeys.v26335, maskMove45), (EN.Certificate.SharedKeys.v27062, maskMove70), (EN.Certificate.SharedKeys.v27140, maskMove46), (EN.Certificate.SharedKeys.v24892, maskMove83), (EN.Certificate.SharedKeys.v24993, maskMove49), (EN.Certificate.SharedKeys.v27308, maskMove72), (EN.Certificate.SharedKeys.v27346, maskMove50), (EN.Certificate.SharedKeys.v28542, maskMove84), (EN.Certificate.SharedKeys.v28608, maskMove53), (EN.Certificate.SharedKeys.v29213, maskMove74), (EN.Certificate.SharedKeys.v29291, maskMove54), (EN.Certificate.SharedKeys.v27942, maskMove85), (EN.Certificate.SharedKeys.v27984, maskMove57), (EN.Certificate.SharedKeys.v29356, maskMove76), (EN.Certificate.SharedKeys.v29434, maskMove58), (EN.Certificate.SharedKeys.v29997, maskMove86), (EN.Certificate.SharedKeys.v30040, maskMove61), (EN.Certificate.SharedKeys.v30123, maskMove78), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-161903) 8388608, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05535, maskMove1), (EN.Certificate.SharedKeys.v18030, maskMove87), (EN.Certificate.SharedKeys.v18259, maskMove35), (EN.Certificate.SharedKeys.v18992, maskMove65), (EN.Certificate.SharedKeys.v19152, maskMove36), (EN.Certificate.SharedKeys.v22187, maskMove80), (EN.Certificate.SharedKeys.v22363, maskMove37), (EN.Certificate.SharedKeys.v22923, maskMove66), (EN.Certificate.SharedKeys.v23020, maskMove38), (EN.Certificate.SharedKeys.v25651, maskMove88), (EN.Certificate.SharedKeys.v25703, maskMove43), (EN.Certificate.SharedKeys.v26115, maskMove69), (EN.Certificate.SharedKeys.v26226, maskMove44), (EN.Certificate.SharedKeys.v26290, maskMove82), (EN.Certificate.SharedKeys.v26335, maskMove45), (EN.Certificate.SharedKeys.v27062, maskMove70), (EN.Certificate.SharedKeys.v27140, maskMove46), (EN.Certificate.SharedKeys.v27473, maskMove89), (EN.Certificate.SharedKeys.v27564, maskMove51), (EN.Certificate.SharedKeys.v27787, maskMove73), (EN.Certificate.SharedKeys.v27878, maskMove52), (EN.Certificate.SharedKeys.v28542, maskMove84), (EN.Certificate.SharedKeys.v28608, maskMove53), (EN.Certificate.SharedKeys.v29213, maskMove74), (EN.Certificate.SharedKeys.v29291, maskMove54), (EN.Certificate.SharedKeys.v29708, maskMove90), (EN.Certificate.SharedKeys.v29774, maskMove59), (EN.Certificate.SharedKeys.v29914, maskMove77), (EN.Certificate.SharedKeys.v29960, maskMove60), (EN.Certificate.SharedKeys.v29997, maskMove86), (EN.Certificate.SharedKeys.v30040, maskMove61), (EN.Certificate.SharedKeys.v30123, maskMove78), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2479795) 33554432, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05534, maskMove1), (EN.Certificate.SharedKeys.v18097, maskMove91), (EN.Certificate.SharedKeys.v18314, maskMove39), (EN.Certificate.SharedKeys.v22231, maskMove67), (EN.Certificate.SharedKeys.v22401, maskMove40), (EN.Certificate.SharedKeys.v19112, maskMove81), (EN.Certificate.SharedKeys.v19272, maskMove41), (EN.Certificate.SharedKeys.v22961, maskMove68), (EN.Certificate.SharedKeys.v23083, maskMove42), (EN.Certificate.SharedKeys.v25651, maskMove88), (EN.Certificate.SharedKeys.v25703, maskMove43), (EN.Certificate.SharedKeys.v26115, maskMove69), (EN.Certificate.SharedKeys.v26226, maskMove44), (EN.Certificate.SharedKeys.v26290, maskMove82), (EN.Certificate.SharedKeys.v26335, maskMove45), (EN.Certificate.SharedKeys.v27062, maskMove70), (EN.Certificate.SharedKeys.v27140, maskMove46), (EN.Certificate.SharedKeys.v27617, maskMove92), (EN.Certificate.SharedKeys.v27652, maskMove55), (EN.Certificate.SharedKeys.v28662, maskMove75), (EN.Certificate.SharedKeys.v28728, maskMove56), (EN.Certificate.SharedKeys.v27942, maskMove85), (EN.Certificate.SharedKeys.v27984, maskMove57), (EN.Certificate.SharedKeys.v29356, maskMove76), (EN.Certificate.SharedKeys.v29434, maskMove58), (EN.Certificate.SharedKeys.v29708, maskMove90), (EN.Certificate.SharedKeys.v29774, maskMove59), (EN.Certificate.SharedKeys.v29914, maskMove77), (EN.Certificate.SharedKeys.v29960, maskMove60), (EN.Certificate.SharedKeys.v29997, maskMove86), (EN.Certificate.SharedKeys.v30040, maskMove61), (EN.Certificate.SharedKeys.v30123, maskMove78), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1233987) 67108864, #[(⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05533, maskMove1), (EN.Certificate.SharedKeys.v24486, maskMove93), (EN.Certificate.SharedKeys.v24568, maskMove47), (EN.Certificate.SharedKeys.v24872, maskMove71), (EN.Certificate.SharedKeys.v24940, maskMove48), (EN.Certificate.SharedKeys.v24892, maskMove83), (EN.Certificate.SharedKeys.v24993, maskMove49), (EN.Certificate.SharedKeys.v27308, maskMove72), (EN.Certificate.SharedKeys.v27346, maskMove50), (EN.Certificate.SharedKeys.v27473, maskMove89), (EN.Certificate.SharedKeys.v27564, maskMove51), (EN.Certificate.SharedKeys.v27787, maskMove73), (EN.Certificate.SharedKeys.v27878, maskMove52), (EN.Certificate.SharedKeys.v28542, maskMove84), (EN.Certificate.SharedKeys.v28608, maskMove53), (EN.Certificate.SharedKeys.v29213, maskMove74), (EN.Certificate.SharedKeys.v29291, maskMove54), (EN.Certificate.SharedKeys.v27617, maskMove92), (EN.Certificate.SharedKeys.v27652, maskMove55), (EN.Certificate.SharedKeys.v28662, maskMove75), (EN.Certificate.SharedKeys.v28728, maskMove56), (EN.Certificate.SharedKeys.v27942, maskMove85), (EN.Certificate.SharedKeys.v27984, maskMove57), (EN.Certificate.SharedKeys.v29356, maskMove76), (EN.Certificate.SharedKeys.v29434, maskMove58), (EN.Certificate.SharedKeys.v29708, maskMove90), (EN.Certificate.SharedKeys.v29774, maskMove59), (EN.Certificate.SharedKeys.v29914, maskMove77), (EN.Certificate.SharedKeys.v29960, maskMove60), (EN.Certificate.SharedKeys.v29997, maskMove86), (EN.Certificate.SharedKeys.v30040, maskMove61), (EN.Certificate.SharedKeys.v30123, maskMove78), (EN.Certificate.SharedKeys.v30214, maskMove62)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-165497) 16777216, #[(⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02640, maskMove0), (EN.Certificate.SharedKeys.v05545, maskMove1), (EN.Certificate.SharedKeys.v07653, maskMove2), (EN.Certificate.SharedKeys.v07787, maskMove3), (EN.Certificate.SharedKeys.v10536, maskMove4), (EN.Certificate.SharedKeys.v09618, maskMove94), (EN.Certificate.SharedKeys.v10626, maskMove6), (EN.Certificate.SharedKeys.v12880, maskMove7), (EN.Certificate.SharedKeys.v13728, maskMove8), (EN.Certificate.SharedKeys.v09910, maskMove9), (EN.Certificate.SharedKeys.v13110, maskMove10), (EN.Certificate.SharedKeys.v11175, maskMove11), (EN.Certificate.SharedKeys.v13938, maskMove12), (EN.Certificate.SharedKeys.v13462, maskMove95), (EN.Certificate.SharedKeys.v13969, maskMove14), (EN.Certificate.SharedKeys.v14832, maskMove15), (EN.Certificate.SharedKeys.v15074, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1950445) 67108864, #[(⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02639, maskMove0), (EN.Certificate.SharedKeys.v05649, maskMove96), (EN.Certificate.SharedKeys.v07653, maskMove2), (EN.Certificate.SharedKeys.v09711, maskMove26), (EN.Certificate.SharedKeys.v10536, maskMove4), (EN.Certificate.SharedKeys.v07825, maskMove18), (EN.Certificate.SharedKeys.v10626, maskMove6), (EN.Certificate.SharedKeys.v12964, maskMove20), (EN.Certificate.SharedKeys.v13728, maskMove8), (EN.Certificate.SharedKeys.v10033, maskMove30), (EN.Certificate.SharedKeys.v13110, maskMove10), (EN.Certificate.SharedKeys.v13572, maskMove28), (EN.Certificate.SharedKeys.v13938, maskMove12), (EN.Certificate.SharedKeys.v11199, maskMove22), (EN.Certificate.SharedKeys.v13969, maskMove14), (EN.Certificate.SharedKeys.v14860, maskMove24), (EN.Certificate.SharedKeys.v15074, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-4799231) 67108864, #[(⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02638, maskMove0), (EN.Certificate.SharedKeys.v06387, maskMove25), (EN.Certificate.SharedKeys.v07787, maskMove3), (EN.Certificate.SharedKeys.v09711, maskMove26), (EN.Certificate.SharedKeys.v10536, maskMove4), (EN.Certificate.SharedKeys.v12547, maskMove97), (EN.Certificate.SharedKeys.v12880, maskMove7), (EN.Certificate.SharedKeys.v12964, maskMove20), (EN.Certificate.SharedKeys.v13728, maskMove8), (EN.Certificate.SharedKeys.v10404, maskMove98), (EN.Certificate.SharedKeys.v11175, maskMove11), (EN.Certificate.SharedKeys.v13572, maskMove28), (EN.Certificate.SharedKeys.v13938, maskMove12), (EN.Certificate.SharedKeys.v14679, maskMove99), (EN.Certificate.SharedKeys.v14832, maskMove15), (EN.Certificate.SharedKeys.v14860, maskMove24), (EN.Certificate.SharedKeys.v15074, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1390081) 33554432, #[(⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02637, maskMove0), (EN.Certificate.SharedKeys.v06211, maskMove17), (EN.Certificate.SharedKeys.v09618, maskMove94), (EN.Certificate.SharedKeys.v07825, maskMove18), (EN.Certificate.SharedKeys.v10626, maskMove6), (EN.Certificate.SharedKeys.v12547, maskMove97), (EN.Certificate.SharedKeys.v12880, maskMove7), (EN.Certificate.SharedKeys.v12964, maskMove20), (EN.Certificate.SharedKeys.v13728, maskMove8), (EN.Certificate.SharedKeys.v10278, maskMove100), (EN.Certificate.SharedKeys.v13462, maskMove95), (EN.Certificate.SharedKeys.v11199, maskMove22), (EN.Certificate.SharedKeys.v13969, maskMove14), (EN.Certificate.SharedKeys.v14679, maskMove99), (EN.Certificate.SharedKeys.v14832, maskMove15), (EN.Certificate.SharedKeys.v14860, maskMove24), (EN.Certificate.SharedKeys.v15074, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3000931) 67108864, #[(⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02636, maskMove0), (EN.Certificate.SharedKeys.v08318, maskMove29), (EN.Certificate.SharedKeys.v09910, maskMove9), (EN.Certificate.SharedKeys.v10033, maskMove30), (EN.Certificate.SharedKeys.v13110, maskMove10), (EN.Certificate.SharedKeys.v10404, maskMove98), (EN.Certificate.SharedKeys.v11175, maskMove11), (EN.Certificate.SharedKeys.v13572, maskMove28), (EN.Certificate.SharedKeys.v13938, maskMove12), (EN.Certificate.SharedKeys.v10278, maskMove100), (EN.Certificate.SharedKeys.v13462, maskMove95), (EN.Certificate.SharedKeys.v11199, maskMove22), (EN.Certificate.SharedKeys.v13969, maskMove14), (EN.Certificate.SharedKeys.v14679, maskMove99), (EN.Certificate.SharedKeys.v14832, maskMove15), (EN.Certificate.SharedKeys.v14860, maskMove24), (EN.Certificate.SharedKeys.v15074, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (570301) 33554432, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05545, maskMove1), (EN.Certificate.SharedKeys.v16354, maskMove31), (EN.Certificate.SharedKeys.v17142, maskMove32), (EN.Certificate.SharedKeys.v17179, maskMove33), (EN.Certificate.SharedKeys.v18755, maskMove34), (EN.Certificate.SharedKeys.v18252, maskMove101), (EN.Certificate.SharedKeys.v19153, maskMove36), (EN.Certificate.SharedKeys.v22365, maskMove37), (EN.Certificate.SharedKeys.v23031, maskMove38), (EN.Certificate.SharedKeys.v18315, maskMove39), (EN.Certificate.SharedKeys.v22413, maskMove40), (EN.Certificate.SharedKeys.v19275, maskMove41), (EN.Certificate.SharedKeys.v23094, maskMove42), (EN.Certificate.SharedKeys.v25695, maskMove102), (EN.Certificate.SharedKeys.v26237, maskMove44), (EN.Certificate.SharedKeys.v26346, maskMove45), (EN.Certificate.SharedKeys.v27141, maskMove46), (EN.Certificate.SharedKeys.v24578, maskMove47), (EN.Certificate.SharedKeys.v24950, maskMove48), (EN.Certificate.SharedKeys.v25004, maskMove49), (EN.Certificate.SharedKeys.v27347, maskMove50), (EN.Certificate.SharedKeys.v27574, maskMove51), (EN.Certificate.SharedKeys.v27889, maskMove52), (EN.Certificate.SharedKeys.v28609, maskMove53), (EN.Certificate.SharedKeys.v29292, maskMove54), (EN.Certificate.SharedKeys.v27662, maskMove55), (EN.Certificate.SharedKeys.v28739, maskMove56), (EN.Certificate.SharedKeys.v27995, maskMove57), (EN.Certificate.SharedKeys.v29446, maskMove58), (EN.Certificate.SharedKeys.v29775, maskMove59), (EN.Certificate.SharedKeys.v29961, maskMove60), (EN.Certificate.SharedKeys.v30051, maskMove61), (EN.Certificate.SharedKeys.v30215, maskMove62)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05872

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
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575293
  destination := 44349
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (2204027) 67108864, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05544, maskMove0), (EN.Certificate.SharedKeys.v16917, maskMove1), (EN.Certificate.SharedKeys.v17142, maskMove2), (EN.Certificate.SharedKeys.v18642, maskMove3), (EN.Certificate.SharedKeys.v18755, maskMove4), (EN.Certificate.SharedKeys.v18993, maskMove5), (EN.Certificate.SharedKeys.v19153, maskMove6), (EN.Certificate.SharedKeys.v22924, maskMove7), (EN.Certificate.SharedKeys.v23031, maskMove8), (EN.Certificate.SharedKeys.v22243, maskMove9), (EN.Certificate.SharedKeys.v22413, maskMove10), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23094, maskMove12), (EN.Certificate.SharedKeys.v26116, maskMove13), (EN.Certificate.SharedKeys.v26237, maskMove14), (EN.Certificate.SharedKeys.v27063, maskMove15), (EN.Certificate.SharedKeys.v27141, maskMove16), (EN.Certificate.SharedKeys.v24873, maskMove17), (EN.Certificate.SharedKeys.v24950, maskMove18), (EN.Certificate.SharedKeys.v27309, maskMove19), (EN.Certificate.SharedKeys.v27347, maskMove20), (EN.Certificate.SharedKeys.v27788, maskMove21), (EN.Certificate.SharedKeys.v27889, maskMove22), (EN.Certificate.SharedKeys.v29214, maskMove23), (EN.Certificate.SharedKeys.v29292, maskMove24), (EN.Certificate.SharedKeys.v28673, maskMove25), (EN.Certificate.SharedKeys.v28739, maskMove26), (EN.Certificate.SharedKeys.v29368, maskMove27), (EN.Certificate.SharedKeys.v29446, maskMove28), (EN.Certificate.SharedKeys.v29915, maskMove29), (EN.Certificate.SharedKeys.v29961, maskMove30), (EN.Certificate.SharedKeys.v30124, maskMove31), (EN.Certificate.SharedKeys.v30215, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (582407) 33554432, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05543, maskMove0), (EN.Certificate.SharedKeys.v16948, maskMove33), (EN.Certificate.SharedKeys.v17179, maskMove34), (EN.Certificate.SharedKeys.v18642, maskMove3), (EN.Certificate.SharedKeys.v18755, maskMove4), (EN.Certificate.SharedKeys.v22190, maskMove35), (EN.Certificate.SharedKeys.v22365, maskMove36), (EN.Certificate.SharedKeys.v22924, maskMove7), (EN.Certificate.SharedKeys.v23031, maskMove8), (EN.Certificate.SharedKeys.v19115, maskMove37), (EN.Certificate.SharedKeys.v19275, maskMove38), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23094, maskMove12), (EN.Certificate.SharedKeys.v26292, maskMove39), (EN.Certificate.SharedKeys.v26346, maskMove40), (EN.Certificate.SharedKeys.v27063, maskMove15), (EN.Certificate.SharedKeys.v27141, maskMove16), (EN.Certificate.SharedKeys.v24910, maskMove41), (EN.Certificate.SharedKeys.v25004, maskMove42), (EN.Certificate.SharedKeys.v27309, maskMove19), (EN.Certificate.SharedKeys.v27347, maskMove20), (EN.Certificate.SharedKeys.v28543, maskMove43), (EN.Certificate.SharedKeys.v28609, maskMove44), (EN.Certificate.SharedKeys.v29214, maskMove23), (EN.Certificate.SharedKeys.v29292, maskMove24), (EN.Certificate.SharedKeys.v27944, maskMove45), (EN.Certificate.SharedKeys.v27995, maskMove46), (EN.Certificate.SharedKeys.v29368, maskMove27), (EN.Certificate.SharedKeys.v29446, maskMove28), (EN.Certificate.SharedKeys.v30008, maskMove47), (EN.Certificate.SharedKeys.v30051, maskMove48), (EN.Certificate.SharedKeys.v30124, maskMove31), (EN.Certificate.SharedKeys.v30215, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-358969) 16777216, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05542, maskMove0), (EN.Certificate.SharedKeys.v18019, maskMove49), (EN.Certificate.SharedKeys.v18252, maskMove50), (EN.Certificate.SharedKeys.v18993, maskMove5), (EN.Certificate.SharedKeys.v19153, maskMove6), (EN.Certificate.SharedKeys.v22190, maskMove35), (EN.Certificate.SharedKeys.v22365, maskMove36), (EN.Certificate.SharedKeys.v22924, maskMove7), (EN.Certificate.SharedKeys.v23031, maskMove8), (EN.Certificate.SharedKeys.v25641, maskMove51), (EN.Certificate.SharedKeys.v25695, maskMove52), (EN.Certificate.SharedKeys.v26116, maskMove13), (EN.Certificate.SharedKeys.v26237, maskMove14), (EN.Certificate.SharedKeys.v26292, maskMove39), (EN.Certificate.SharedKeys.v26346, maskMove40), (EN.Certificate.SharedKeys.v27063, maskMove15), (EN.Certificate.SharedKeys.v27141, maskMove16), (EN.Certificate.SharedKeys.v27474, maskMove53), (EN.Certificate.SharedKeys.v27574, maskMove54), (EN.Certificate.SharedKeys.v27788, maskMove21), (EN.Certificate.SharedKeys.v27889, maskMove22), (EN.Certificate.SharedKeys.v28543, maskMove43), (EN.Certificate.SharedKeys.v28609, maskMove44), (EN.Certificate.SharedKeys.v29214, maskMove23), (EN.Certificate.SharedKeys.v29292, maskMove24), (EN.Certificate.SharedKeys.v29709, maskMove55), (EN.Certificate.SharedKeys.v29775, maskMove56), (EN.Certificate.SharedKeys.v29915, maskMove29), (EN.Certificate.SharedKeys.v29961, maskMove30), (EN.Certificate.SharedKeys.v30008, maskMove47), (EN.Certificate.SharedKeys.v30051, maskMove48), (EN.Certificate.SharedKeys.v30124, maskMove31), (EN.Certificate.SharedKeys.v30215, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-499093) 16777216, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05541, maskMove0), (EN.Certificate.SharedKeys.v18098, maskMove57), (EN.Certificate.SharedKeys.v18315, maskMove58), (EN.Certificate.SharedKeys.v22243, maskMove9), (EN.Certificate.SharedKeys.v22413, maskMove10), (EN.Certificate.SharedKeys.v19115, maskMove37), (EN.Certificate.SharedKeys.v19275, maskMove38), (EN.Certificate.SharedKeys.v22974, maskMove11), (EN.Certificate.SharedKeys.v23094, maskMove12), (EN.Certificate.SharedKeys.v25641, maskMove51), (EN.Certificate.SharedKeys.v25695, maskMove52), (EN.Certificate.SharedKeys.v26116, maskMove13), (EN.Certificate.SharedKeys.v26237, maskMove14), (EN.Certificate.SharedKeys.v26292, maskMove39), (EN.Certificate.SharedKeys.v26346, maskMove40), (EN.Certificate.SharedKeys.v27063, maskMove15), (EN.Certificate.SharedKeys.v27141, maskMove16), (EN.Certificate.SharedKeys.v27619, maskMove59), (EN.Certificate.SharedKeys.v27662, maskMove60), (EN.Certificate.SharedKeys.v28673, maskMove25), (EN.Certificate.SharedKeys.v28739, maskMove26), (EN.Certificate.SharedKeys.v27944, maskMove45), (EN.Certificate.SharedKeys.v27995, maskMove46), (EN.Certificate.SharedKeys.v29368, maskMove27), (EN.Certificate.SharedKeys.v29446, maskMove28), (EN.Certificate.SharedKeys.v29709, maskMove55), (EN.Certificate.SharedKeys.v29775, maskMove56), (EN.Certificate.SharedKeys.v29915, maskMove29), (EN.Certificate.SharedKeys.v29961, maskMove30), (EN.Certificate.SharedKeys.v30008, maskMove47), (EN.Certificate.SharedKeys.v30051, maskMove48), (EN.Certificate.SharedKeys.v30124, maskMove31), (EN.Certificate.SharedKeys.v30215, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157827) 67108864, #[(⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05540, maskMove0), (EN.Certificate.SharedKeys.v24495, maskMove61), (EN.Certificate.SharedKeys.v24578, maskMove62), (EN.Certificate.SharedKeys.v24873, maskMove17), (EN.Certificate.SharedKeys.v24950, maskMove18), (EN.Certificate.SharedKeys.v24910, maskMove41), (EN.Certificate.SharedKeys.v25004, maskMove42), (EN.Certificate.SharedKeys.v27309, maskMove19), (EN.Certificate.SharedKeys.v27347, maskMove20), (EN.Certificate.SharedKeys.v27474, maskMove53), (EN.Certificate.SharedKeys.v27574, maskMove54), (EN.Certificate.SharedKeys.v27788, maskMove21), (EN.Certificate.SharedKeys.v27889, maskMove22), (EN.Certificate.SharedKeys.v28543, maskMove43), (EN.Certificate.SharedKeys.v28609, maskMove44), (EN.Certificate.SharedKeys.v29214, maskMove23), (EN.Certificate.SharedKeys.v29292, maskMove24), (EN.Certificate.SharedKeys.v27619, maskMove59), (EN.Certificate.SharedKeys.v27662, maskMove60), (EN.Certificate.SharedKeys.v28673, maskMove25), (EN.Certificate.SharedKeys.v28739, maskMove26), (EN.Certificate.SharedKeys.v27944, maskMove45), (EN.Certificate.SharedKeys.v27995, maskMove46), (EN.Certificate.SharedKeys.v29368, maskMove27), (EN.Certificate.SharedKeys.v29446, maskMove28), (EN.Certificate.SharedKeys.v29709, maskMove55), (EN.Certificate.SharedKeys.v29775, maskMove56), (EN.Certificate.SharedKeys.v29915, maskMove29), (EN.Certificate.SharedKeys.v29961, maskMove30), (EN.Certificate.SharedKeys.v30008, maskMove47), (EN.Certificate.SharedKeys.v30051, maskMove48), (EN.Certificate.SharedKeys.v30124, maskMove31), (EN.Certificate.SharedKeys.v30215, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-17987) 16777216, #[(⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02661, maskMove63), (EN.Certificate.SharedKeys.v05552, maskMove0), (EN.Certificate.SharedKeys.v07660, maskMove64), (EN.Certificate.SharedKeys.v07761, maskMove65), (EN.Certificate.SharedKeys.v10543, maskMove66), (EN.Certificate.SharedKeys.v09630, maskMove67), (EN.Certificate.SharedKeys.v10640, maskMove68), (EN.Certificate.SharedKeys.v12893, maskMove69), (EN.Certificate.SharedKeys.v13735, maskMove70), (EN.Certificate.SharedKeys.v09819, maskMove71), (EN.Certificate.SharedKeys.v13074, maskMove72), (EN.Certificate.SharedKeys.v11094, maskMove73), (EN.Certificate.SharedKeys.v13906, maskMove74), (EN.Certificate.SharedKeys.v13502, maskMove75), (EN.Certificate.SharedKeys.v13996, maskMove76), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v15081, maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (910923) 33554432, #[(⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02660, maskMove63), (EN.Certificate.SharedKeys.v05656, maskMove79), (EN.Certificate.SharedKeys.v07660, maskMove64), (EN.Certificate.SharedKeys.v09718, maskMove80), (EN.Certificate.SharedKeys.v10543, maskMove66), (EN.Certificate.SharedKeys.v07838, maskMove81), (EN.Certificate.SharedKeys.v10640, maskMove68), (EN.Certificate.SharedKeys.v12970, maskMove82), (EN.Certificate.SharedKeys.v13735, maskMove70), (EN.Certificate.SharedKeys.v09998, maskMove83), (EN.Certificate.SharedKeys.v13074, maskMove72), (EN.Certificate.SharedKeys.v13532, maskMove84), (EN.Certificate.SharedKeys.v13906, maskMove74), (EN.Certificate.SharedKeys.v11219, maskMove85), (EN.Certificate.SharedKeys.v13996, maskMove76), (EN.Certificate.SharedKeys.v14866, maskMove86), (EN.Certificate.SharedKeys.v15081, maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1050359) 16777216, #[(⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02659, maskMove63), (EN.Certificate.SharedKeys.v06373, maskMove87), (EN.Certificate.SharedKeys.v07761, maskMove65), (EN.Certificate.SharedKeys.v09718, maskMove80), (EN.Certificate.SharedKeys.v10543, maskMove66), (EN.Certificate.SharedKeys.v12555, maskMove88), (EN.Certificate.SharedKeys.v12893, maskMove69), (EN.Certificate.SharedKeys.v12970, maskMove82), (EN.Certificate.SharedKeys.v13735, maskMove70), (EN.Certificate.SharedKeys.v10371, maskMove89), (EN.Certificate.SharedKeys.v11094, maskMove73), (EN.Certificate.SharedKeys.v13532, maskMove84), (EN.Certificate.SharedKeys.v13906, maskMove74), (EN.Certificate.SharedKeys.v14665, maskMove90), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v14866, maskMove86), (EN.Certificate.SharedKeys.v15081, maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1155707) 33554432, #[(⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02658, maskMove63), (EN.Certificate.SharedKeys.v06253, maskMove91), (EN.Certificate.SharedKeys.v09630, maskMove67), (EN.Certificate.SharedKeys.v07838, maskMove81), (EN.Certificate.SharedKeys.v10640, maskMove68), (EN.Certificate.SharedKeys.v12555, maskMove88), (EN.Certificate.SharedKeys.v12893, maskMove69), (EN.Certificate.SharedKeys.v12970, maskMove82), (EN.Certificate.SharedKeys.v13735, maskMove70), (EN.Certificate.SharedKeys.v10296, maskMove92), (EN.Certificate.SharedKeys.v13502, maskMove75), (EN.Certificate.SharedKeys.v11219, maskMove85), (EN.Certificate.SharedKeys.v13996, maskMove76), (EN.Certificate.SharedKeys.v14665, maskMove90), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v14866, maskMove86), (EN.Certificate.SharedKeys.v15081, maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1990949) 67108864, #[(⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02657, maskMove63), (EN.Certificate.SharedKeys.v08258, maskMove93), (EN.Certificate.SharedKeys.v09819, maskMove71), (EN.Certificate.SharedKeys.v09998, maskMove83), (EN.Certificate.SharedKeys.v13074, maskMove72), (EN.Certificate.SharedKeys.v10371, maskMove89), (EN.Certificate.SharedKeys.v11094, maskMove73), (EN.Certificate.SharedKeys.v13532, maskMove84), (EN.Certificate.SharedKeys.v13906, maskMove74), (EN.Certificate.SharedKeys.v10296, maskMove92), (EN.Certificate.SharedKeys.v13502, maskMove75), (EN.Certificate.SharedKeys.v11219, maskMove85), (EN.Certificate.SharedKeys.v13996, maskMove76), (EN.Certificate.SharedKeys.v14665, maskMove90), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v14866, maskMove86), (EN.Certificate.SharedKeys.v15081, maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1341581) 33554432, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05552, maskMove0), (EN.Certificate.SharedKeys.v16355, maskMove94), (EN.Certificate.SharedKeys.v17143, maskMove2), (EN.Certificate.SharedKeys.v17174, maskMove34), (EN.Certificate.SharedKeys.v18756, maskMove4), (EN.Certificate.SharedKeys.v18254, maskMove50), (EN.Certificate.SharedKeys.v19155, maskMove6), (EN.Certificate.SharedKeys.v22367, maskMove36), (EN.Certificate.SharedKeys.v23032, maskMove8), (EN.Certificate.SharedKeys.v18300, maskMove58), (EN.Certificate.SharedKeys.v22406, maskMove10), (EN.Certificate.SharedKeys.v19261, maskMove38), (EN.Certificate.SharedKeys.v23088, maskMove12), (EN.Certificate.SharedKeys.v25697, maskMove52), (EN.Certificate.SharedKeys.v26238, maskMove14), (EN.Certificate.SharedKeys.v26338, maskMove40), (EN.Certificate.SharedKeys.v27142, maskMove16), (EN.Certificate.SharedKeys.v24579, maskMove62), (EN.Certificate.SharedKeys.v24952, maskMove18), (EN.Certificate.SharedKeys.v24998, maskMove95), (EN.Certificate.SharedKeys.v27348, maskMove96), (EN.Certificate.SharedKeys.v27576, maskMove54), (EN.Certificate.SharedKeys.v27891, maskMove22), (EN.Certificate.SharedKeys.v28610, maskMove44), (EN.Certificate.SharedKeys.v29293, maskMove24), (EN.Certificate.SharedKeys.v27655, maskMove60), (EN.Certificate.SharedKeys.v28731, maskMove26), (EN.Certificate.SharedKeys.v27987, maskMove46), (EN.Certificate.SharedKeys.v29437, maskMove28), (EN.Certificate.SharedKeys.v29776, maskMove56), (EN.Certificate.SharedKeys.v29962, maskMove30), (EN.Certificate.SharedKeys.v30043, maskMove48), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2000881) 67108864, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05551, maskMove0), (EN.Certificate.SharedKeys.v16918, maskMove1), (EN.Certificate.SharedKeys.v17143, maskMove2), (EN.Certificate.SharedKeys.v18643, maskMove3), (EN.Certificate.SharedKeys.v18756, maskMove4), (EN.Certificate.SharedKeys.v18994, maskMove5), (EN.Certificate.SharedKeys.v19155, maskMove6), (EN.Certificate.SharedKeys.v22925, maskMove7), (EN.Certificate.SharedKeys.v23032, maskMove8), (EN.Certificate.SharedKeys.v22236, maskMove9), (EN.Certificate.SharedKeys.v22406, maskMove10), (EN.Certificate.SharedKeys.v22966, maskMove11), (EN.Certificate.SharedKeys.v23088, maskMove12), (EN.Certificate.SharedKeys.v26117, maskMove13), (EN.Certificate.SharedKeys.v26238, maskMove14), (EN.Certificate.SharedKeys.v27064, maskMove15), (EN.Certificate.SharedKeys.v27142, maskMove16), (EN.Certificate.SharedKeys.v24875, maskMove17), (EN.Certificate.SharedKeys.v24952, maskMove18), (EN.Certificate.SharedKeys.v27311, maskMove19), (EN.Certificate.SharedKeys.v27348, maskMove96), (EN.Certificate.SharedKeys.v27790, maskMove21), (EN.Certificate.SharedKeys.v27891, maskMove22), (EN.Certificate.SharedKeys.v29215, maskMove23), (EN.Certificate.SharedKeys.v29293, maskMove24), (EN.Certificate.SharedKeys.v28665, maskMove25), (EN.Certificate.SharedKeys.v28731, maskMove26), (EN.Certificate.SharedKeys.v29359, maskMove27), (EN.Certificate.SharedKeys.v29437, maskMove28), (EN.Certificate.SharedKeys.v29916, maskMove29), (EN.Certificate.SharedKeys.v29962, maskMove30), (EN.Certificate.SharedKeys.v30125, maskMove31), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (939911) 67108864, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05550, maskMove0), (EN.Certificate.SharedKeys.v16942, maskMove33), (EN.Certificate.SharedKeys.v17174, maskMove34), (EN.Certificate.SharedKeys.v18643, maskMove3), (EN.Certificate.SharedKeys.v18756, maskMove4), (EN.Certificate.SharedKeys.v22191, maskMove35), (EN.Certificate.SharedKeys.v22367, maskMove36), (EN.Certificate.SharedKeys.v22925, maskMove7), (EN.Certificate.SharedKeys.v23032, maskMove8), (EN.Certificate.SharedKeys.v19100, maskMove37), (EN.Certificate.SharedKeys.v19261, maskMove38), (EN.Certificate.SharedKeys.v22966, maskMove11), (EN.Certificate.SharedKeys.v23088, maskMove12), (EN.Certificate.SharedKeys.v26284, maskMove39), (EN.Certificate.SharedKeys.v26338, maskMove40), (EN.Certificate.SharedKeys.v27064, maskMove15), (EN.Certificate.SharedKeys.v27142, maskMove16), (EN.Certificate.SharedKeys.v24904, maskMove41), (EN.Certificate.SharedKeys.v24998, maskMove95), (EN.Certificate.SharedKeys.v27311, maskMove19), (EN.Certificate.SharedKeys.v27348, maskMove96), (EN.Certificate.SharedKeys.v28544, maskMove43), (EN.Certificate.SharedKeys.v28610, maskMove44), (EN.Certificate.SharedKeys.v29215, maskMove23), (EN.Certificate.SharedKeys.v29293, maskMove24), (EN.Certificate.SharedKeys.v27937, maskMove97), (EN.Certificate.SharedKeys.v27987, maskMove46), (EN.Certificate.SharedKeys.v29359, maskMove27), (EN.Certificate.SharedKeys.v29437, maskMove28), (EN.Certificate.SharedKeys.v30000, maskMove47), (EN.Certificate.SharedKeys.v30043, maskMove48), (EN.Certificate.SharedKeys.v30125, maskMove31), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1680221) 67108864, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05549, maskMove0), (EN.Certificate.SharedKeys.v18021, maskMove49), (EN.Certificate.SharedKeys.v18254, maskMove50), (EN.Certificate.SharedKeys.v18994, maskMove5), (EN.Certificate.SharedKeys.v19155, maskMove6), (EN.Certificate.SharedKeys.v22191, maskMove35), (EN.Certificate.SharedKeys.v22367, maskMove36), (EN.Certificate.SharedKeys.v22925, maskMove7), (EN.Certificate.SharedKeys.v23032, maskMove8), (EN.Certificate.SharedKeys.v25642, maskMove98), (EN.Certificate.SharedKeys.v25697, maskMove52), (EN.Certificate.SharedKeys.v26117, maskMove13), (EN.Certificate.SharedKeys.v26238, maskMove14), (EN.Certificate.SharedKeys.v26284, maskMove39), (EN.Certificate.SharedKeys.v26338, maskMove40), (EN.Certificate.SharedKeys.v27064, maskMove15), (EN.Certificate.SharedKeys.v27142, maskMove16), (EN.Certificate.SharedKeys.v27476, maskMove53), (EN.Certificate.SharedKeys.v27576, maskMove54), (EN.Certificate.SharedKeys.v27790, maskMove21), (EN.Certificate.SharedKeys.v27891, maskMove22), (EN.Certificate.SharedKeys.v28544, maskMove43), (EN.Certificate.SharedKeys.v28610, maskMove44), (EN.Certificate.SharedKeys.v29215, maskMove23), (EN.Certificate.SharedKeys.v29293, maskMove24), (EN.Certificate.SharedKeys.v29710, maskMove55), (EN.Certificate.SharedKeys.v29776, maskMove56), (EN.Certificate.SharedKeys.v29916, maskMove29), (EN.Certificate.SharedKeys.v29962, maskMove30), (EN.Certificate.SharedKeys.v30000, maskMove47), (EN.Certificate.SharedKeys.v30043, maskMove48), (EN.Certificate.SharedKeys.v30125, maskMove31), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2326971) 67108864, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05548, maskMove0), (EN.Certificate.SharedKeys.v18085, maskMove57), (EN.Certificate.SharedKeys.v18300, maskMove58), (EN.Certificate.SharedKeys.v22236, maskMove9), (EN.Certificate.SharedKeys.v22406, maskMove10), (EN.Certificate.SharedKeys.v19100, maskMove37), (EN.Certificate.SharedKeys.v19261, maskMove38), (EN.Certificate.SharedKeys.v22966, maskMove11), (EN.Certificate.SharedKeys.v23088, maskMove12), (EN.Certificate.SharedKeys.v25642, maskMove98), (EN.Certificate.SharedKeys.v25697, maskMove52), (EN.Certificate.SharedKeys.v26117, maskMove13), (EN.Certificate.SharedKeys.v26238, maskMove14), (EN.Certificate.SharedKeys.v26284, maskMove39), (EN.Certificate.SharedKeys.v26338, maskMove40), (EN.Certificate.SharedKeys.v27064, maskMove15), (EN.Certificate.SharedKeys.v27142, maskMove16), (EN.Certificate.SharedKeys.v27613, maskMove99), (EN.Certificate.SharedKeys.v27655, maskMove60), (EN.Certificate.SharedKeys.v28665, maskMove25), (EN.Certificate.SharedKeys.v28731, maskMove26), (EN.Certificate.SharedKeys.v27937, maskMove97), (EN.Certificate.SharedKeys.v27987, maskMove46), (EN.Certificate.SharedKeys.v29359, maskMove27), (EN.Certificate.SharedKeys.v29437, maskMove28), (EN.Certificate.SharedKeys.v29710, maskMove55), (EN.Certificate.SharedKeys.v29776, maskMove56), (EN.Certificate.SharedKeys.v29916, maskMove29), (EN.Certificate.SharedKeys.v29962, maskMove30), (EN.Certificate.SharedKeys.v30000, maskMove47), (EN.Certificate.SharedKeys.v30043, maskMove48), (EN.Certificate.SharedKeys.v30125, maskMove31), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1090799) 33554432, #[(⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05547, maskMove0), (EN.Certificate.SharedKeys.v24496, maskMove61), (EN.Certificate.SharedKeys.v24579, maskMove62), (EN.Certificate.SharedKeys.v24875, maskMove17), (EN.Certificate.SharedKeys.v24952, maskMove18), (EN.Certificate.SharedKeys.v24904, maskMove41), (EN.Certificate.SharedKeys.v24998, maskMove95), (EN.Certificate.SharedKeys.v27311, maskMove19), (EN.Certificate.SharedKeys.v27348, maskMove96), (EN.Certificate.SharedKeys.v27476, maskMove53), (EN.Certificate.SharedKeys.v27576, maskMove54), (EN.Certificate.SharedKeys.v27790, maskMove21), (EN.Certificate.SharedKeys.v27891, maskMove22), (EN.Certificate.SharedKeys.v28544, maskMove43), (EN.Certificate.SharedKeys.v28610, maskMove44), (EN.Certificate.SharedKeys.v29215, maskMove23), (EN.Certificate.SharedKeys.v29293, maskMove24), (EN.Certificate.SharedKeys.v27613, maskMove99), (EN.Certificate.SharedKeys.v27655, maskMove60), (EN.Certificate.SharedKeys.v28665, maskMove25), (EN.Certificate.SharedKeys.v28731, maskMove26), (EN.Certificate.SharedKeys.v27937, maskMove97), (EN.Certificate.SharedKeys.v27987, maskMove46), (EN.Certificate.SharedKeys.v29359, maskMove27), (EN.Certificate.SharedKeys.v29437, maskMove28), (EN.Certificate.SharedKeys.v29710, maskMove55), (EN.Certificate.SharedKeys.v29776, maskMove56), (EN.Certificate.SharedKeys.v29916, maskMove29), (EN.Certificate.SharedKeys.v29962, maskMove30), (EN.Certificate.SharedKeys.v30000, maskMove47), (EN.Certificate.SharedKeys.v30043, maskMove48), (EN.Certificate.SharedKeys.v30125, maskMove31), (EN.Certificate.SharedKeys.v30216, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05872
end
