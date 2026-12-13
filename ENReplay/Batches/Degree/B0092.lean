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
namespace EN.Certificate.ReplayDegreeRows.Rows05888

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
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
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
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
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
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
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
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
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
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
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
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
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
  source := 1182077
  destination := 44343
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
  source := 1198461
  destination := 44475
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
  source := 1575293
  destination := 44349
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
  source := 1591677
  destination := 44413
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
  source := 1706365
  destination := 44859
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
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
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
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (164465) 4194304, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05559, maskMove0), (EN.Certificate.SharedKeys.v16356, maskMove1), (EN.Certificate.SharedKeys.v17144, maskMove2), (EN.Certificate.SharedKeys.v17181, maskMove3), (EN.Certificate.SharedKeys.v18757, maskMove4), (EN.Certificate.SharedKeys.v18256, maskMove5), (EN.Certificate.SharedKeys.v19156, maskMove6), (EN.Certificate.SharedKeys.v22368, maskMove7), (EN.Certificate.SharedKeys.v23033, maskMove8), (EN.Certificate.SharedKeys.v18317, maskMove9), (EN.Certificate.SharedKeys.v22414, maskMove10), (EN.Certificate.SharedKeys.v19276, maskMove11), (EN.Certificate.SharedKeys.v23095, maskMove12), (EN.Certificate.SharedKeys.v25699, maskMove13), (EN.Certificate.SharedKeys.v26239, maskMove14), (EN.Certificate.SharedKeys.v26347, maskMove15), (EN.Certificate.SharedKeys.v27143, maskMove16), (EN.Certificate.SharedKeys.v24572, maskMove17), (EN.Certificate.SharedKeys.v24951, maskMove18), (EN.Certificate.SharedKeys.v24998, maskMove19), (EN.Certificate.SharedKeys.v27348, maskMove20), (EN.Certificate.SharedKeys.v27575, maskMove21), (EN.Certificate.SharedKeys.v27890, maskMove22), (EN.Certificate.SharedKeys.v28611, maskMove23), (EN.Certificate.SharedKeys.v29294, maskMove24), (EN.Certificate.SharedKeys.v27663, maskMove25), (EN.Certificate.SharedKeys.v28740, maskMove26), (EN.Certificate.SharedKeys.v27996, maskMove27), (EN.Certificate.SharedKeys.v29447, maskMove28), (EN.Certificate.SharedKeys.v29777, maskMove29), (EN.Certificate.SharedKeys.v29963, maskMove30), (EN.Certificate.SharedKeys.v30052, maskMove31), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-310105) 8388608, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05558, maskMove0), (EN.Certificate.SharedKeys.v16919, maskMove33), (EN.Certificate.SharedKeys.v17144, maskMove2), (EN.Certificate.SharedKeys.v18644, maskMove34), (EN.Certificate.SharedKeys.v18757, maskMove4), (EN.Certificate.SharedKeys.v18995, maskMove35), (EN.Certificate.SharedKeys.v19156, maskMove6), (EN.Certificate.SharedKeys.v22926, maskMove36), (EN.Certificate.SharedKeys.v23033, maskMove8), (EN.Certificate.SharedKeys.v22244, maskMove37), (EN.Certificate.SharedKeys.v22414, maskMove10), (EN.Certificate.SharedKeys.v22975, maskMove38), (EN.Certificate.SharedKeys.v23095, maskMove12), (EN.Certificate.SharedKeys.v26118, maskMove39), (EN.Certificate.SharedKeys.v26239, maskMove14), (EN.Certificate.SharedKeys.v27065, maskMove40), (EN.Certificate.SharedKeys.v27143, maskMove16), (EN.Certificate.SharedKeys.v24874, maskMove41), (EN.Certificate.SharedKeys.v24951, maskMove18), (EN.Certificate.SharedKeys.v27310, maskMove42), (EN.Certificate.SharedKeys.v27348, maskMove20), (EN.Certificate.SharedKeys.v27789, maskMove43), (EN.Certificate.SharedKeys.v27890, maskMove22), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v29294, maskMove24), (EN.Certificate.SharedKeys.v28674, maskMove45), (EN.Certificate.SharedKeys.v28740, maskMove26), (EN.Certificate.SharedKeys.v29369, maskMove46), (EN.Certificate.SharedKeys.v29447, maskMove28), (EN.Certificate.SharedKeys.v29917, maskMove47), (EN.Certificate.SharedKeys.v29963, maskMove30), (EN.Certificate.SharedKeys.v30126, maskMove48), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1887207) 67108864, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05557, maskMove0), (EN.Certificate.SharedKeys.v16949, maskMove49), (EN.Certificate.SharedKeys.v17181, maskMove3), (EN.Certificate.SharedKeys.v18644, maskMove34), (EN.Certificate.SharedKeys.v18757, maskMove4), (EN.Certificate.SharedKeys.v22192, maskMove50), (EN.Certificate.SharedKeys.v22368, maskMove7), (EN.Certificate.SharedKeys.v22926, maskMove36), (EN.Certificate.SharedKeys.v23033, maskMove8), (EN.Certificate.SharedKeys.v19116, maskMove51), (EN.Certificate.SharedKeys.v19276, maskMove11), (EN.Certificate.SharedKeys.v22975, maskMove38), (EN.Certificate.SharedKeys.v23095, maskMove12), (EN.Certificate.SharedKeys.v26293, maskMove52), (EN.Certificate.SharedKeys.v26347, maskMove15), (EN.Certificate.SharedKeys.v27065, maskMove40), (EN.Certificate.SharedKeys.v27143, maskMove16), (EN.Certificate.SharedKeys.v24897, maskMove53), (EN.Certificate.SharedKeys.v24998, maskMove19), (EN.Certificate.SharedKeys.v27310, maskMove42), (EN.Certificate.SharedKeys.v27348, maskMove20), (EN.Certificate.SharedKeys.v28545, maskMove54), (EN.Certificate.SharedKeys.v28611, maskMove23), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v29294, maskMove24), (EN.Certificate.SharedKeys.v27945, maskMove55), (EN.Certificate.SharedKeys.v27996, maskMove27), (EN.Certificate.SharedKeys.v29369, maskMove46), (EN.Certificate.SharedKeys.v29447, maskMove28), (EN.Certificate.SharedKeys.v30009, maskMove56), (EN.Certificate.SharedKeys.v30052, maskMove31), (EN.Certificate.SharedKeys.v30126, maskMove48), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2055425) 67108864, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05556, maskMove0), (EN.Certificate.SharedKeys.v18022, maskMove57), (EN.Certificate.SharedKeys.v18256, maskMove5), (EN.Certificate.SharedKeys.v18995, maskMove35), (EN.Certificate.SharedKeys.v19156, maskMove6), (EN.Certificate.SharedKeys.v22192, maskMove50), (EN.Certificate.SharedKeys.v22368, maskMove7), (EN.Certificate.SharedKeys.v22926, maskMove36), (EN.Certificate.SharedKeys.v23033, maskMove8), (EN.Certificate.SharedKeys.v25643, maskMove58), (EN.Certificate.SharedKeys.v25699, maskMove13), (EN.Certificate.SharedKeys.v26118, maskMove39), (EN.Certificate.SharedKeys.v26239, maskMove14), (EN.Certificate.SharedKeys.v26293, maskMove52), (EN.Certificate.SharedKeys.v26347, maskMove15), (EN.Certificate.SharedKeys.v27065, maskMove40), (EN.Certificate.SharedKeys.v27143, maskMove16), (EN.Certificate.SharedKeys.v27475, maskMove59), (EN.Certificate.SharedKeys.v27575, maskMove21), (EN.Certificate.SharedKeys.v27789, maskMove43), (EN.Certificate.SharedKeys.v27890, maskMove22), (EN.Certificate.SharedKeys.v28545, maskMove54), (EN.Certificate.SharedKeys.v28611, maskMove23), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v29294, maskMove24), (EN.Certificate.SharedKeys.v29711, maskMove60), (EN.Certificate.SharedKeys.v29777, maskMove29), (EN.Certificate.SharedKeys.v29917, maskMove47), (EN.Certificate.SharedKeys.v29963, maskMove30), (EN.Certificate.SharedKeys.v30009, maskMove56), (EN.Certificate.SharedKeys.v30052, maskMove31), (EN.Certificate.SharedKeys.v30126, maskMove48), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-447259) 16777216, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05555, maskMove0), (EN.Certificate.SharedKeys.v18099, maskMove61), (EN.Certificate.SharedKeys.v18317, maskMove9), (EN.Certificate.SharedKeys.v22244, maskMove37), (EN.Certificate.SharedKeys.v22414, maskMove10), (EN.Certificate.SharedKeys.v19116, maskMove51), (EN.Certificate.SharedKeys.v19276, maskMove11), (EN.Certificate.SharedKeys.v22975, maskMove38), (EN.Certificate.SharedKeys.v23095, maskMove12), (EN.Certificate.SharedKeys.v25643, maskMove58), (EN.Certificate.SharedKeys.v25699, maskMove13), (EN.Certificate.SharedKeys.v26118, maskMove39), (EN.Certificate.SharedKeys.v26239, maskMove14), (EN.Certificate.SharedKeys.v26293, maskMove52), (EN.Certificate.SharedKeys.v26347, maskMove15), (EN.Certificate.SharedKeys.v27065, maskMove40), (EN.Certificate.SharedKeys.v27143, maskMove16), (EN.Certificate.SharedKeys.v27620, maskMove62), (EN.Certificate.SharedKeys.v27663, maskMove25), (EN.Certificate.SharedKeys.v28674, maskMove45), (EN.Certificate.SharedKeys.v28740, maskMove26), (EN.Certificate.SharedKeys.v27945, maskMove55), (EN.Certificate.SharedKeys.v27996, maskMove27), (EN.Certificate.SharedKeys.v29369, maskMove46), (EN.Certificate.SharedKeys.v29447, maskMove28), (EN.Certificate.SharedKeys.v29711, maskMove60), (EN.Certificate.SharedKeys.v29777, maskMove29), (EN.Certificate.SharedKeys.v29917, maskMove47), (EN.Certificate.SharedKeys.v29963, maskMove30), (EN.Certificate.SharedKeys.v30009, maskMove56), (EN.Certificate.SharedKeys.v30052, maskMove31), (EN.Certificate.SharedKeys.v30126, maskMove48), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-955071) 16777216, #[(⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05554, maskMove0), (EN.Certificate.SharedKeys.v24489, maskMove63), (EN.Certificate.SharedKeys.v24572, maskMove17), (EN.Certificate.SharedKeys.v24874, maskMove41), (EN.Certificate.SharedKeys.v24951, maskMove18), (EN.Certificate.SharedKeys.v24897, maskMove53), (EN.Certificate.SharedKeys.v24998, maskMove19), (EN.Certificate.SharedKeys.v27310, maskMove42), (EN.Certificate.SharedKeys.v27348, maskMove20), (EN.Certificate.SharedKeys.v27475, maskMove59), (EN.Certificate.SharedKeys.v27575, maskMove21), (EN.Certificate.SharedKeys.v27789, maskMove43), (EN.Certificate.SharedKeys.v27890, maskMove22), (EN.Certificate.SharedKeys.v28545, maskMove54), (EN.Certificate.SharedKeys.v28611, maskMove23), (EN.Certificate.SharedKeys.v29216, maskMove44), (EN.Certificate.SharedKeys.v29294, maskMove24), (EN.Certificate.SharedKeys.v27620, maskMove62), (EN.Certificate.SharedKeys.v27663, maskMove25), (EN.Certificate.SharedKeys.v28674, maskMove45), (EN.Certificate.SharedKeys.v28740, maskMove26), (EN.Certificate.SharedKeys.v27945, maskMove55), (EN.Certificate.SharedKeys.v27996, maskMove27), (EN.Certificate.SharedKeys.v29369, maskMove46), (EN.Certificate.SharedKeys.v29447, maskMove28), (EN.Certificate.SharedKeys.v29711, maskMove60), (EN.Certificate.SharedKeys.v29777, maskMove29), (EN.Certificate.SharedKeys.v29917, maskMove47), (EN.Certificate.SharedKeys.v29963, maskMove30), (EN.Certificate.SharedKeys.v30009, maskMove56), (EN.Certificate.SharedKeys.v30052, maskMove31), (EN.Certificate.SharedKeys.v30126, maskMove48), (EN.Certificate.SharedKeys.v30217, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1890203) 67108864, #[(⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02673, maskMove64), (EN.Certificate.SharedKeys.v05566, maskMove65), (EN.Certificate.SharedKeys.v07664, maskMove66), (EN.Certificate.SharedKeys.v09658, maskMove67), (EN.Certificate.SharedKeys.v10549, maskMove68), (EN.Certificate.SharedKeys.v07800, maskMove69), (EN.Certificate.SharedKeys.v10550, maskMove70), (EN.Certificate.SharedKeys.v12900, maskMove71), (EN.Certificate.SharedKeys.v13740, maskMove72), (EN.Certificate.SharedKeys.v09938, maskMove73), (EN.Certificate.SharedKeys.v13114, maskMove74), (EN.Certificate.SharedKeys.v13495, maskMove75), (EN.Certificate.SharedKeys.v13943, maskMove76), (EN.Certificate.SharedKeys.v11182, maskMove77), (EN.Certificate.SharedKeys.v13945, maskMove78), (EN.Certificate.SharedKeys.v14843, maskMove79), (EN.Certificate.SharedKeys.v15086, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-254851) 16777216, #[(⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02674, maskMove64), (EN.Certificate.SharedKeys.v05565, maskMove0), (EN.Certificate.SharedKeys.v07664, maskMove66), (EN.Certificate.SharedKeys.v07798, maskMove81), (EN.Certificate.SharedKeys.v10549, maskMove68), (EN.Certificate.SharedKeys.v09656, maskMove82), (EN.Certificate.SharedKeys.v10550, maskMove70), (EN.Certificate.SharedKeys.v12899, maskMove83), (EN.Certificate.SharedKeys.v13740, maskMove72), (EN.Certificate.SharedKeys.v09935, maskMove84), (EN.Certificate.SharedKeys.v13114, maskMove74), (EN.Certificate.SharedKeys.v11179, maskMove85), (EN.Certificate.SharedKeys.v13943, maskMove76), (EN.Certificate.SharedKeys.v13496, maskMove86), (EN.Certificate.SharedKeys.v13945, maskMove78), (EN.Certificate.SharedKeys.v14840, maskMove87), (EN.Certificate.SharedKeys.v15086, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (300797) 33554432, #[(⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02671, maskMove64), (EN.Certificate.SharedKeys.v06247, maskMove88), (EN.Certificate.SharedKeys.v09656, maskMove82), (EN.Certificate.SharedKeys.v07800, maskMove69), (EN.Certificate.SharedKeys.v10550, maskMove70), (EN.Certificate.SharedKeys.v12558, maskMove89), (EN.Certificate.SharedKeys.v12899, maskMove83), (EN.Certificate.SharedKeys.v12900, maskMove71), (EN.Certificate.SharedKeys.v13740, maskMove72), (EN.Certificate.SharedKeys.v10305, maskMove90), (EN.Certificate.SharedKeys.v13496, maskMove86), (EN.Certificate.SharedKeys.v11182, maskMove77), (EN.Certificate.SharedKeys.v13945, maskMove78), (EN.Certificate.SharedKeys.v14682, maskMove91), (EN.Certificate.SharedKeys.v14840, maskMove87), (EN.Certificate.SharedKeys.v14843, maskMove79), (EN.Certificate.SharedKeys.v15086, maskMove80)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-972357) 8388608, #[(⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02672, maskMove64), (EN.Certificate.SharedKeys.v06246, maskMove92), (EN.Certificate.SharedKeys.v07798, maskMove81), (EN.Certificate.SharedKeys.v09658, maskMove67), (EN.Certificate.SharedKeys.v10549, maskMove68), (EN.Certificate.SharedKeys.v12558, maskMove89), (EN.Certificate.SharedKeys.v12899, maskMove83), (EN.Certificate.SharedKeys.v12900, maskMove71), (EN.Certificate.SharedKeys.v13740, maskMove72), (EN.Certificate.SharedKeys.v10303, maskMove93), (EN.Certificate.SharedKeys.v11179, maskMove85), (EN.Certificate.SharedKeys.v13495, maskMove75), (EN.Certificate.SharedKeys.v13943, maskMove76), (EN.Certificate.SharedKeys.v14682, maskMove91), (EN.Certificate.SharedKeys.v14840, maskMove87), (EN.Certificate.SharedKeys.v14843, maskMove79), (EN.Certificate.SharedKeys.v15086, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5523527) 67108864, #[(⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02670, maskMove64), (EN.Certificate.SharedKeys.v08323, maskMove94), (EN.Certificate.SharedKeys.v09935, maskMove84), (EN.Certificate.SharedKeys.v09938, maskMove73), (EN.Certificate.SharedKeys.v13114, maskMove74), (EN.Certificate.SharedKeys.v10303, maskMove93), (EN.Certificate.SharedKeys.v11179, maskMove85), (EN.Certificate.SharedKeys.v13495, maskMove75), (EN.Certificate.SharedKeys.v13943, maskMove76), (EN.Certificate.SharedKeys.v10305, maskMove90), (EN.Certificate.SharedKeys.v13496, maskMove86), (EN.Certificate.SharedKeys.v11182, maskMove77), (EN.Certificate.SharedKeys.v13945, maskMove78), (EN.Certificate.SharedKeys.v14682, maskMove91), (EN.Certificate.SharedKeys.v14840, maskMove87), (EN.Certificate.SharedKeys.v14843, maskMove79), (EN.Certificate.SharedKeys.v15086, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4257517) 67108864, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05566, maskMove0), (EN.Certificate.SharedKeys.v16357, maskMove1), (EN.Certificate.SharedKeys.v17145, maskMove2), (EN.Certificate.SharedKeys.v17182, maskMove3), (EN.Certificate.SharedKeys.v18758, maskMove4), (EN.Certificate.SharedKeys.v18259, maskMove5), (EN.Certificate.SharedKeys.v19158, maskMove6), (EN.Certificate.SharedKeys.v22369, maskMove7), (EN.Certificate.SharedKeys.v23035, maskMove8), (EN.Certificate.SharedKeys.v18320, maskMove9), (EN.Certificate.SharedKeys.v22415, maskMove10), (EN.Certificate.SharedKeys.v19277, maskMove11), (EN.Certificate.SharedKeys.v23096, maskMove12), (EN.Certificate.SharedKeys.v25703, maskMove13), (EN.Certificate.SharedKeys.v26241, maskMove14), (EN.Certificate.SharedKeys.v26351, maskMove15), (EN.Certificate.SharedKeys.v27148, maskMove16), (EN.Certificate.SharedKeys.v24580, maskMove17), (EN.Certificate.SharedKeys.v24954, maskMove18), (EN.Certificate.SharedKeys.v25005, maskMove19), (EN.Certificate.SharedKeys.v27350, maskMove20), (EN.Certificate.SharedKeys.v27577, maskMove21), (EN.Certificate.SharedKeys.v27893, maskMove22), (EN.Certificate.SharedKeys.v28615, maskMove23), (EN.Certificate.SharedKeys.v29299, maskMove24), (EN.Certificate.SharedKeys.v27666, maskMove25), (EN.Certificate.SharedKeys.v28744, maskMove26), (EN.Certificate.SharedKeys.v28000, maskMove27), (EN.Certificate.SharedKeys.v29452, maskMove28), (EN.Certificate.SharedKeys.v29781, maskMove29), (EN.Certificate.SharedKeys.v29967, maskMove30), (EN.Certificate.SharedKeys.v30055, maskMove31), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-206643) 67108864, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05565, maskMove0), (EN.Certificate.SharedKeys.v16920, maskMove33), (EN.Certificate.SharedKeys.v17145, maskMove2), (EN.Certificate.SharedKeys.v18645, maskMove34), (EN.Certificate.SharedKeys.v18758, maskMove4), (EN.Certificate.SharedKeys.v18996, maskMove35), (EN.Certificate.SharedKeys.v19158, maskMove6), (EN.Certificate.SharedKeys.v22927, maskMove36), (EN.Certificate.SharedKeys.v23035, maskMove8), (EN.Certificate.SharedKeys.v22245, maskMove37), (EN.Certificate.SharedKeys.v22415, maskMove10), (EN.Certificate.SharedKeys.v22976, maskMove38), (EN.Certificate.SharedKeys.v23096, maskMove12), (EN.Certificate.SharedKeys.v26120, maskMove39), (EN.Certificate.SharedKeys.v26241, maskMove14), (EN.Certificate.SharedKeys.v27070, maskMove40), (EN.Certificate.SharedKeys.v27148, maskMove16), (EN.Certificate.SharedKeys.v24877, maskMove95), (EN.Certificate.SharedKeys.v24954, maskMove18), (EN.Certificate.SharedKeys.v27313, maskMove96), (EN.Certificate.SharedKeys.v27350, maskMove20), (EN.Certificate.SharedKeys.v27792, maskMove43), (EN.Certificate.SharedKeys.v27893, maskMove22), (EN.Certificate.SharedKeys.v29221, maskMove44), (EN.Certificate.SharedKeys.v29299, maskMove24), (EN.Certificate.SharedKeys.v28678, maskMove45), (EN.Certificate.SharedKeys.v28744, maskMove26), (EN.Certificate.SharedKeys.v29374, maskMove46), (EN.Certificate.SharedKeys.v29452, maskMove28), (EN.Certificate.SharedKeys.v29921, maskMove47), (EN.Certificate.SharedKeys.v29967, maskMove30), (EN.Certificate.SharedKeys.v30127, maskMove48), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-976759) 33554432, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05564, maskMove0), (EN.Certificate.SharedKeys.v16950, maskMove49), (EN.Certificate.SharedKeys.v17182, maskMove3), (EN.Certificate.SharedKeys.v18645, maskMove34), (EN.Certificate.SharedKeys.v18758, maskMove4), (EN.Certificate.SharedKeys.v22193, maskMove50), (EN.Certificate.SharedKeys.v22369, maskMove7), (EN.Certificate.SharedKeys.v22927, maskMove36), (EN.Certificate.SharedKeys.v23035, maskMove8), (EN.Certificate.SharedKeys.v19117, maskMove51), (EN.Certificate.SharedKeys.v19277, maskMove11), (EN.Certificate.SharedKeys.v22976, maskMove38), (EN.Certificate.SharedKeys.v23096, maskMove12), (EN.Certificate.SharedKeys.v26295, maskMove52), (EN.Certificate.SharedKeys.v26351, maskMove15), (EN.Certificate.SharedKeys.v27070, maskMove40), (EN.Certificate.SharedKeys.v27148, maskMove16), (EN.Certificate.SharedKeys.v24911, maskMove53), (EN.Certificate.SharedKeys.v25005, maskMove19), (EN.Certificate.SharedKeys.v27313, maskMove96), (EN.Certificate.SharedKeys.v27350, maskMove20), (EN.Certificate.SharedKeys.v28549, maskMove54), (EN.Certificate.SharedKeys.v28615, maskMove23), (EN.Certificate.SharedKeys.v29221, maskMove44), (EN.Certificate.SharedKeys.v29299, maskMove24), (EN.Certificate.SharedKeys.v27949, maskMove97), (EN.Certificate.SharedKeys.v28000, maskMove27), (EN.Certificate.SharedKeys.v29374, maskMove46), (EN.Certificate.SharedKeys.v29452, maskMove28), (EN.Certificate.SharedKeys.v30012, maskMove56), (EN.Certificate.SharedKeys.v30055, maskMove31), (EN.Certificate.SharedKeys.v30127, maskMove48), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6919661) 67108864, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05563, maskMove0), (EN.Certificate.SharedKeys.v18025, maskMove57), (EN.Certificate.SharedKeys.v18259, maskMove5), (EN.Certificate.SharedKeys.v18996, maskMove35), (EN.Certificate.SharedKeys.v19158, maskMove6), (EN.Certificate.SharedKeys.v22193, maskMove50), (EN.Certificate.SharedKeys.v22369, maskMove7), (EN.Certificate.SharedKeys.v22927, maskMove36), (EN.Certificate.SharedKeys.v23035, maskMove8), (EN.Certificate.SharedKeys.v25646, maskMove58), (EN.Certificate.SharedKeys.v25703, maskMove13), (EN.Certificate.SharedKeys.v26120, maskMove39), (EN.Certificate.SharedKeys.v26241, maskMove14), (EN.Certificate.SharedKeys.v26295, maskMove52), (EN.Certificate.SharedKeys.v26351, maskMove15), (EN.Certificate.SharedKeys.v27070, maskMove40), (EN.Certificate.SharedKeys.v27148, maskMove16), (EN.Certificate.SharedKeys.v27477, maskMove59), (EN.Certificate.SharedKeys.v27577, maskMove21), (EN.Certificate.SharedKeys.v27792, maskMove43), (EN.Certificate.SharedKeys.v27893, maskMove22), (EN.Certificate.SharedKeys.v28549, maskMove54), (EN.Certificate.SharedKeys.v28615, maskMove23), (EN.Certificate.SharedKeys.v29221, maskMove44), (EN.Certificate.SharedKeys.v29299, maskMove24), (EN.Certificate.SharedKeys.v29715, maskMove60), (EN.Certificate.SharedKeys.v29781, maskMove29), (EN.Certificate.SharedKeys.v29921, maskMove47), (EN.Certificate.SharedKeys.v29967, maskMove30), (EN.Certificate.SharedKeys.v30012, maskMove56), (EN.Certificate.SharedKeys.v30055, maskMove31), (EN.Certificate.SharedKeys.v30127, maskMove48), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1152773) 67108864, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05562, maskMove0), (EN.Certificate.SharedKeys.v18102, maskMove61), (EN.Certificate.SharedKeys.v18320, maskMove9), (EN.Certificate.SharedKeys.v22245, maskMove37), (EN.Certificate.SharedKeys.v22415, maskMove10), (EN.Certificate.SharedKeys.v19117, maskMove51), (EN.Certificate.SharedKeys.v19277, maskMove11), (EN.Certificate.SharedKeys.v22976, maskMove38), (EN.Certificate.SharedKeys.v23096, maskMove12), (EN.Certificate.SharedKeys.v25646, maskMove58), (EN.Certificate.SharedKeys.v25703, maskMove13), (EN.Certificate.SharedKeys.v26120, maskMove39), (EN.Certificate.SharedKeys.v26241, maskMove14), (EN.Certificate.SharedKeys.v26295, maskMove52), (EN.Certificate.SharedKeys.v26351, maskMove15), (EN.Certificate.SharedKeys.v27070, maskMove40), (EN.Certificate.SharedKeys.v27148, maskMove16), (EN.Certificate.SharedKeys.v27623, maskMove98), (EN.Certificate.SharedKeys.v27666, maskMove25), (EN.Certificate.SharedKeys.v28678, maskMove45), (EN.Certificate.SharedKeys.v28744, maskMove26), (EN.Certificate.SharedKeys.v27949, maskMove97), (EN.Certificate.SharedKeys.v28000, maskMove27), (EN.Certificate.SharedKeys.v29374, maskMove46), (EN.Certificate.SharedKeys.v29452, maskMove28), (EN.Certificate.SharedKeys.v29715, maskMove60), (EN.Certificate.SharedKeys.v29781, maskMove29), (EN.Certificate.SharedKeys.v29921, maskMove47), (EN.Certificate.SharedKeys.v29967, maskMove30), (EN.Certificate.SharedKeys.v30012, maskMove56), (EN.Certificate.SharedKeys.v30055, maskMove31), (EN.Certificate.SharedKeys.v30127, maskMove48), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05904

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
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (7151) 524288, #[(⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05561, maskMove0), (EN.Certificate.SharedKeys.v24497, maskMove1), (EN.Certificate.SharedKeys.v24580, maskMove2), (EN.Certificate.SharedKeys.v24877, maskMove3), (EN.Certificate.SharedKeys.v24954, maskMove4), (EN.Certificate.SharedKeys.v24911, maskMove5), (EN.Certificate.SharedKeys.v25005, maskMove6), (EN.Certificate.SharedKeys.v27313, maskMove7), (EN.Certificate.SharedKeys.v27350, maskMove8), (EN.Certificate.SharedKeys.v27477, maskMove9), (EN.Certificate.SharedKeys.v27577, maskMove10), (EN.Certificate.SharedKeys.v27792, maskMove11), (EN.Certificate.SharedKeys.v27893, maskMove12), (EN.Certificate.SharedKeys.v28549, maskMove13), (EN.Certificate.SharedKeys.v28615, maskMove14), (EN.Certificate.SharedKeys.v29221, maskMove15), (EN.Certificate.SharedKeys.v29299, maskMove16), (EN.Certificate.SharedKeys.v27623, maskMove17), (EN.Certificate.SharedKeys.v27666, maskMove18), (EN.Certificate.SharedKeys.v28678, maskMove19), (EN.Certificate.SharedKeys.v28744, maskMove20), (EN.Certificate.SharedKeys.v27949, maskMove21), (EN.Certificate.SharedKeys.v28000, maskMove22), (EN.Certificate.SharedKeys.v29374, maskMove23), (EN.Certificate.SharedKeys.v29452, maskMove24), (EN.Certificate.SharedKeys.v29715, maskMove25), (EN.Certificate.SharedKeys.v29781, maskMove26), (EN.Certificate.SharedKeys.v29921, maskMove27), (EN.Certificate.SharedKeys.v29967, maskMove28), (EN.Certificate.SharedKeys.v30012, maskMove29), (EN.Certificate.SharedKeys.v30055, maskMove30), (EN.Certificate.SharedKeys.v30127, maskMove31), (EN.Certificate.SharedKeys.v30218, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (225569) 8388608, #[(⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02695, maskMove33), (EN.Certificate.SharedKeys.v05573, maskMove0), (EN.Certificate.SharedKeys.v07671, maskMove34), (EN.Certificate.SharedKeys.v07821, maskMove35), (EN.Certificate.SharedKeys.v10564, maskMove36), (EN.Certificate.SharedKeys.v09665, maskMove37), (EN.Certificate.SharedKeys.v10591, maskMove38), (EN.Certificate.SharedKeys.v12907, maskMove39), (EN.Certificate.SharedKeys.v13747, maskMove40), (EN.Certificate.SharedKeys.v09924, maskMove41), (EN.Certificate.SharedKeys.v13079, maskMove42), (EN.Certificate.SharedKeys.v11195, maskMove43), (EN.Certificate.SharedKeys.v13964, maskMove44), (EN.Certificate.SharedKeys.v13488, maskMove45), (EN.Certificate.SharedKeys.v13911, maskMove46), (EN.Certificate.SharedKeys.v14857, maskMove47), (EN.Certificate.SharedKeys.v15093, maskMove48)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1776431) 33554432, #[(⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02694, maskMove33), (EN.Certificate.SharedKeys.v05600, maskMove49), (EN.Certificate.SharedKeys.v07671, maskMove34), (EN.Certificate.SharedKeys.v09696, maskMove50), (EN.Certificate.SharedKeys.v10564, maskMove36), (EN.Certificate.SharedKeys.v07765, maskMove51), (EN.Certificate.SharedKeys.v10591, maskMove38), (EN.Certificate.SharedKeys.v12939, maskMove52), (EN.Certificate.SharedKeys.v13747, maskMove40), (EN.Certificate.SharedKeys.v09844, maskMove53), (EN.Certificate.SharedKeys.v13079, maskMove42), (EN.Certificate.SharedKeys.v13591, maskMove54), (EN.Certificate.SharedKeys.v13964, maskMove44), (EN.Certificate.SharedKeys.v11098, maskMove55), (EN.Certificate.SharedKeys.v13911, maskMove46), (EN.Certificate.SharedKeys.v14808, maskMove56), (EN.Certificate.SharedKeys.v15093, maskMove48)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1853153) 67108864, #[(⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02693, maskMove33), (EN.Certificate.SharedKeys.v06394, maskMove57), (EN.Certificate.SharedKeys.v07821, maskMove35), (EN.Certificate.SharedKeys.v09696, maskMove50), (EN.Certificate.SharedKeys.v10564, maskMove36), (EN.Certificate.SharedKeys.v12565, maskMove58), (EN.Certificate.SharedKeys.v12907, maskMove39), (EN.Certificate.SharedKeys.v12939, maskMove52), (EN.Certificate.SharedKeys.v13747, maskMove40), (EN.Certificate.SharedKeys.v10396, maskMove59), (EN.Certificate.SharedKeys.v11195, maskMove43), (EN.Certificate.SharedKeys.v13591, maskMove54), (EN.Certificate.SharedKeys.v13964, maskMove44), (EN.Certificate.SharedKeys.v14672, maskMove60), (EN.Certificate.SharedKeys.v14857, maskMove47), (EN.Certificate.SharedKeys.v14808, maskMove56), (EN.Certificate.SharedKeys.v15093, maskMove48)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2626471) 67108864, #[(⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02692, maskMove33), (EN.Certificate.SharedKeys.v06239, maskMove61), (EN.Certificate.SharedKeys.v09665, maskMove37), (EN.Certificate.SharedKeys.v07765, maskMove51), (EN.Certificate.SharedKeys.v10591, maskMove38), (EN.Certificate.SharedKeys.v12565, maskMove58), (EN.Certificate.SharedKeys.v12907, maskMove39), (EN.Certificate.SharedKeys.v12939, maskMove52), (EN.Certificate.SharedKeys.v13747, maskMove40), (EN.Certificate.SharedKeys.v10290, maskMove62), (EN.Certificate.SharedKeys.v13488, maskMove45), (EN.Certificate.SharedKeys.v11098, maskMove55), (EN.Certificate.SharedKeys.v13911, maskMove46), (EN.Certificate.SharedKeys.v14672, maskMove60), (EN.Certificate.SharedKeys.v14857, maskMove47), (EN.Certificate.SharedKeys.v14808, maskMove56), (EN.Certificate.SharedKeys.v15093, maskMove48)]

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
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-193585) 8388608, #[(⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02691, maskMove33), (EN.Certificate.SharedKeys.v08263, maskMove63), (EN.Certificate.SharedKeys.v09924, maskMove41), (EN.Certificate.SharedKeys.v09844, maskMove53), (EN.Certificate.SharedKeys.v13079, maskMove42), (EN.Certificate.SharedKeys.v10396, maskMove59), (EN.Certificate.SharedKeys.v11195, maskMove43), (EN.Certificate.SharedKeys.v13591, maskMove54), (EN.Certificate.SharedKeys.v13964, maskMove44), (EN.Certificate.SharedKeys.v10290, maskMove62), (EN.Certificate.SharedKeys.v13488, maskMove45), (EN.Certificate.SharedKeys.v11098, maskMove55), (EN.Certificate.SharedKeys.v13911, maskMove46), (EN.Certificate.SharedKeys.v14672, maskMove60), (EN.Certificate.SharedKeys.v14857, maskMove47), (EN.Certificate.SharedKeys.v14808, maskMove56), (EN.Certificate.SharedKeys.v15093, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-237037) 4194304, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05573, maskMove0), (EN.Certificate.SharedKeys.v16358, maskMove64), (EN.Certificate.SharedKeys.v17146, maskMove65), (EN.Certificate.SharedKeys.v17185, maskMove66), (EN.Certificate.SharedKeys.v18760, maskMove67), (EN.Certificate.SharedKeys.v18260, maskMove68), (EN.Certificate.SharedKeys.v19159, maskMove69), (EN.Certificate.SharedKeys.v22370, maskMove70), (EN.Certificate.SharedKeys.v23036, maskMove71), (EN.Certificate.SharedKeys.v18318, maskMove72), (EN.Certificate.SharedKeys.v22417, maskMove73), (EN.Certificate.SharedKeys.v19279, maskMove74), (EN.Certificate.SharedKeys.v23099, maskMove75), (EN.Certificate.SharedKeys.v25702, maskMove76), (EN.Certificate.SharedKeys.v26242, maskMove77), (EN.Certificate.SharedKeys.v26353, maskMove78), (EN.Certificate.SharedKeys.v27149, maskMove79), (EN.Certificate.SharedKeys.v24581, maskMove2), (EN.Certificate.SharedKeys.v24955, maskMove4), (EN.Certificate.SharedKeys.v25007, maskMove6), (EN.Certificate.SharedKeys.v27351, maskMove8), (EN.Certificate.SharedKeys.v27578, maskMove10), (EN.Certificate.SharedKeys.v27894, maskMove12), (EN.Certificate.SharedKeys.v28616, maskMove14), (EN.Certificate.SharedKeys.v29300, maskMove16), (EN.Certificate.SharedKeys.v27668, maskMove18), (EN.Certificate.SharedKeys.v28746, maskMove20), (EN.Certificate.SharedKeys.v28002, maskMove22), (EN.Certificate.SharedKeys.v29454, maskMove24), (EN.Certificate.SharedKeys.v29782, maskMove26), (EN.Certificate.SharedKeys.v29968, maskMove28), (EN.Certificate.SharedKeys.v30057, maskMove30), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (165229) 67108864, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05572, maskMove0), (EN.Certificate.SharedKeys.v16921, maskMove80), (EN.Certificate.SharedKeys.v17146, maskMove65), (EN.Certificate.SharedKeys.v18647, maskMove81), (EN.Certificate.SharedKeys.v18760, maskMove67), (EN.Certificate.SharedKeys.v18997, maskMove82), (EN.Certificate.SharedKeys.v19159, maskMove69), (EN.Certificate.SharedKeys.v22928, maskMove83), (EN.Certificate.SharedKeys.v23036, maskMove71), (EN.Certificate.SharedKeys.v22247, maskMove84), (EN.Certificate.SharedKeys.v22417, maskMove73), (EN.Certificate.SharedKeys.v22980, maskMove85), (EN.Certificate.SharedKeys.v23099, maskMove75), (EN.Certificate.SharedKeys.v26121, maskMove86), (EN.Certificate.SharedKeys.v26242, maskMove77), (EN.Certificate.SharedKeys.v27071, maskMove87), (EN.Certificate.SharedKeys.v27149, maskMove79), (EN.Certificate.SharedKeys.v24878, maskMove3), (EN.Certificate.SharedKeys.v24955, maskMove4), (EN.Certificate.SharedKeys.v27314, maskMove7), (EN.Certificate.SharedKeys.v27351, maskMove8), (EN.Certificate.SharedKeys.v27793, maskMove11), (EN.Certificate.SharedKeys.v27894, maskMove12), (EN.Certificate.SharedKeys.v29222, maskMove15), (EN.Certificate.SharedKeys.v29300, maskMove16), (EN.Certificate.SharedKeys.v28680, maskMove19), (EN.Certificate.SharedKeys.v28746, maskMove20), (EN.Certificate.SharedKeys.v29376, maskMove23), (EN.Certificate.SharedKeys.v29454, maskMove24), (EN.Certificate.SharedKeys.v29922, maskMove27), (EN.Certificate.SharedKeys.v29968, maskMove28), (EN.Certificate.SharedKeys.v30128, maskMove31), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (852509) 67108864, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05571, maskMove0), (EN.Certificate.SharedKeys.v16953, maskMove88), (EN.Certificate.SharedKeys.v17185, maskMove66), (EN.Certificate.SharedKeys.v18647, maskMove81), (EN.Certificate.SharedKeys.v18760, maskMove67), (EN.Certificate.SharedKeys.v22194, maskMove89), (EN.Certificate.SharedKeys.v22370, maskMove70), (EN.Certificate.SharedKeys.v22928, maskMove83), (EN.Certificate.SharedKeys.v23036, maskMove71), (EN.Certificate.SharedKeys.v19120, maskMove90), (EN.Certificate.SharedKeys.v19279, maskMove74), (EN.Certificate.SharedKeys.v22980, maskMove85), (EN.Certificate.SharedKeys.v23099, maskMove75), (EN.Certificate.SharedKeys.v26297, maskMove91), (EN.Certificate.SharedKeys.v26353, maskMove78), (EN.Certificate.SharedKeys.v27071, maskMove87), (EN.Certificate.SharedKeys.v27149, maskMove79), (EN.Certificate.SharedKeys.v24914, maskMove5), (EN.Certificate.SharedKeys.v25007, maskMove6), (EN.Certificate.SharedKeys.v27314, maskMove7), (EN.Certificate.SharedKeys.v27351, maskMove8), (EN.Certificate.SharedKeys.v28550, maskMove13), (EN.Certificate.SharedKeys.v28616, maskMove14), (EN.Certificate.SharedKeys.v29222, maskMove15), (EN.Certificate.SharedKeys.v29300, maskMove16), (EN.Certificate.SharedKeys.v27951, maskMove21), (EN.Certificate.SharedKeys.v28002, maskMove22), (EN.Certificate.SharedKeys.v29376, maskMove23), (EN.Certificate.SharedKeys.v29454, maskMove24), (EN.Certificate.SharedKeys.v30014, maskMove29), (EN.Certificate.SharedKeys.v30057, maskMove30), (EN.Certificate.SharedKeys.v30128, maskMove31), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-821163) 33554432, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05570, maskMove0), (EN.Certificate.SharedKeys.v18026, maskMove92), (EN.Certificate.SharedKeys.v18260, maskMove68), (EN.Certificate.SharedKeys.v18997, maskMove82), (EN.Certificate.SharedKeys.v19159, maskMove69), (EN.Certificate.SharedKeys.v22194, maskMove89), (EN.Certificate.SharedKeys.v22370, maskMove70), (EN.Certificate.SharedKeys.v22928, maskMove83), (EN.Certificate.SharedKeys.v23036, maskMove71), (EN.Certificate.SharedKeys.v25645, maskMove93), (EN.Certificate.SharedKeys.v25702, maskMove76), (EN.Certificate.SharedKeys.v26121, maskMove86), (EN.Certificate.SharedKeys.v26242, maskMove77), (EN.Certificate.SharedKeys.v26297, maskMove91), (EN.Certificate.SharedKeys.v26353, maskMove78), (EN.Certificate.SharedKeys.v27071, maskMove87), (EN.Certificate.SharedKeys.v27149, maskMove79), (EN.Certificate.SharedKeys.v27478, maskMove9), (EN.Certificate.SharedKeys.v27578, maskMove10), (EN.Certificate.SharedKeys.v27793, maskMove11), (EN.Certificate.SharedKeys.v27894, maskMove12), (EN.Certificate.SharedKeys.v28550, maskMove13), (EN.Certificate.SharedKeys.v28616, maskMove14), (EN.Certificate.SharedKeys.v29222, maskMove15), (EN.Certificate.SharedKeys.v29300, maskMove16), (EN.Certificate.SharedKeys.v29716, maskMove25), (EN.Certificate.SharedKeys.v29782, maskMove26), (EN.Certificate.SharedKeys.v29922, maskMove27), (EN.Certificate.SharedKeys.v29968, maskMove28), (EN.Certificate.SharedKeys.v30014, maskMove29), (EN.Certificate.SharedKeys.v30057, maskMove30), (EN.Certificate.SharedKeys.v30128, maskMove31), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1844715) 67108864, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05569, maskMove0), (EN.Certificate.SharedKeys.v18100, maskMove94), (EN.Certificate.SharedKeys.v18318, maskMove72), (EN.Certificate.SharedKeys.v22247, maskMove84), (EN.Certificate.SharedKeys.v22417, maskMove73), (EN.Certificate.SharedKeys.v19120, maskMove90), (EN.Certificate.SharedKeys.v19279, maskMove74), (EN.Certificate.SharedKeys.v22980, maskMove85), (EN.Certificate.SharedKeys.v23099, maskMove75), (EN.Certificate.SharedKeys.v25645, maskMove93), (EN.Certificate.SharedKeys.v25702, maskMove76), (EN.Certificate.SharedKeys.v26121, maskMove86), (EN.Certificate.SharedKeys.v26242, maskMove77), (EN.Certificate.SharedKeys.v26297, maskMove91), (EN.Certificate.SharedKeys.v26353, maskMove78), (EN.Certificate.SharedKeys.v27071, maskMove87), (EN.Certificate.SharedKeys.v27149, maskMove79), (EN.Certificate.SharedKeys.v27625, maskMove17), (EN.Certificate.SharedKeys.v27668, maskMove18), (EN.Certificate.SharedKeys.v28680, maskMove19), (EN.Certificate.SharedKeys.v28746, maskMove20), (EN.Certificate.SharedKeys.v27951, maskMove21), (EN.Certificate.SharedKeys.v28002, maskMove22), (EN.Certificate.SharedKeys.v29376, maskMove23), (EN.Certificate.SharedKeys.v29454, maskMove24), (EN.Certificate.SharedKeys.v29716, maskMove25), (EN.Certificate.SharedKeys.v29782, maskMove26), (EN.Certificate.SharedKeys.v29922, maskMove27), (EN.Certificate.SharedKeys.v29968, maskMove28), (EN.Certificate.SharedKeys.v30014, maskMove29), (EN.Certificate.SharedKeys.v30057, maskMove30), (EN.Certificate.SharedKeys.v30128, maskMove31), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3477189) 33554432, #[(⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05568, maskMove0), (EN.Certificate.SharedKeys.v24498, maskMove1), (EN.Certificate.SharedKeys.v24581, maskMove2), (EN.Certificate.SharedKeys.v24878, maskMove3), (EN.Certificate.SharedKeys.v24955, maskMove4), (EN.Certificate.SharedKeys.v24914, maskMove5), (EN.Certificate.SharedKeys.v25007, maskMove6), (EN.Certificate.SharedKeys.v27314, maskMove7), (EN.Certificate.SharedKeys.v27351, maskMove8), (EN.Certificate.SharedKeys.v27478, maskMove9), (EN.Certificate.SharedKeys.v27578, maskMove10), (EN.Certificate.SharedKeys.v27793, maskMove11), (EN.Certificate.SharedKeys.v27894, maskMove12), (EN.Certificate.SharedKeys.v28550, maskMove13), (EN.Certificate.SharedKeys.v28616, maskMove14), (EN.Certificate.SharedKeys.v29222, maskMove15), (EN.Certificate.SharedKeys.v29300, maskMove16), (EN.Certificate.SharedKeys.v27625, maskMove17), (EN.Certificate.SharedKeys.v27668, maskMove18), (EN.Certificate.SharedKeys.v28680, maskMove19), (EN.Certificate.SharedKeys.v28746, maskMove20), (EN.Certificate.SharedKeys.v27951, maskMove21), (EN.Certificate.SharedKeys.v28002, maskMove22), (EN.Certificate.SharedKeys.v29376, maskMove23), (EN.Certificate.SharedKeys.v29454, maskMove24), (EN.Certificate.SharedKeys.v29716, maskMove25), (EN.Certificate.SharedKeys.v29782, maskMove26), (EN.Certificate.SharedKeys.v29922, maskMove27), (EN.Certificate.SharedKeys.v29968, maskMove28), (EN.Certificate.SharedKeys.v30014, maskMove29), (EN.Certificate.SharedKeys.v30057, maskMove30), (EN.Certificate.SharedKeys.v30128, maskMove31), (EN.Certificate.SharedKeys.v30219, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1900035) 67108864, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02716, maskMove33), (EN.Certificate.SharedKeys.v05580, maskMove0), (EN.Certificate.SharedKeys.v07677, maskMove34), (EN.Certificate.SharedKeys.v07807, maskMove35), (EN.Certificate.SharedKeys.v10578, maskMove36), (EN.Certificate.SharedKeys.v09644, maskMove37), (EN.Certificate.SharedKeys.v10654, maskMove38), (EN.Certificate.SharedKeys.v12914, maskMove39), (EN.Certificate.SharedKeys.v13768, maskMove40), (EN.Certificate.SharedKeys.v09945, maskMove41), (EN.Certificate.SharedKeys.v13120, maskMove95), (EN.Certificate.SharedKeys.v11188, maskMove43), (EN.Certificate.SharedKeys.v13951, maskMove44), (EN.Certificate.SharedKeys.v13476, maskMove45), (EN.Certificate.SharedKeys.v13982, maskMove46), (EN.Certificate.SharedKeys.v14850, maskMove47), (EN.Certificate.SharedKeys.v15100, maskMove48)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3834795) 67108864, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02715, maskMove33), (EN.Certificate.SharedKeys.v05663, maskMove49), (EN.Certificate.SharedKeys.v07677, maskMove34), (EN.Certificate.SharedKeys.v09723, maskMove50), (EN.Certificate.SharedKeys.v10578, maskMove36), (EN.Certificate.SharedKeys.v07832, maskMove51), (EN.Certificate.SharedKeys.v10654, maskMove38), (EN.Certificate.SharedKeys.v12977, maskMove52), (EN.Certificate.SharedKeys.v13768, maskMove40), (EN.Certificate.SharedKeys.v10040, maskMove53), (EN.Certificate.SharedKeys.v13120, maskMove95), (EN.Certificate.SharedKeys.v13577, maskMove96), (EN.Certificate.SharedKeys.v13951, maskMove44), (EN.Certificate.SharedKeys.v11212, maskMove55), (EN.Certificate.SharedKeys.v13982, maskMove46), (EN.Certificate.SharedKeys.v14865, maskMove56), (EN.Certificate.SharedKeys.v15100, maskMove48)]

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
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1936489) 67108864, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02714, maskMove33), (EN.Certificate.SharedKeys.v06289, maskMove57), (EN.Certificate.SharedKeys.v07807, maskMove35), (EN.Certificate.SharedKeys.v09723, maskMove50), (EN.Certificate.SharedKeys.v10578, maskMove36), (EN.Certificate.SharedKeys.v12524, maskMove97), (EN.Certificate.SharedKeys.v12914, maskMove39), (EN.Certificate.SharedKeys.v12977, maskMove52), (EN.Certificate.SharedKeys.v13768, maskMove40), (EN.Certificate.SharedKeys.v10351, maskMove59), (EN.Certificate.SharedKeys.v11188, maskMove43), (EN.Certificate.SharedKeys.v13577, maskMove96), (EN.Certificate.SharedKeys.v13951, maskMove44), (EN.Certificate.SharedKeys.v14660, maskMove98), (EN.Certificate.SharedKeys.v14850, maskMove47), (EN.Certificate.SharedKeys.v14865, maskMove56), (EN.Certificate.SharedKeys.v15100, maskMove48)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-5418309) 67108864, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02713, maskMove33), (EN.Certificate.SharedKeys.v06218, maskMove61), (EN.Certificate.SharedKeys.v09644, maskMove37), (EN.Certificate.SharedKeys.v07832, maskMove51), (EN.Certificate.SharedKeys.v10654, maskMove38), (EN.Certificate.SharedKeys.v12524, maskMove97), (EN.Certificate.SharedKeys.v12914, maskMove39), (EN.Certificate.SharedKeys.v12977, maskMove52), (EN.Certificate.SharedKeys.v13768, maskMove40), (EN.Certificate.SharedKeys.v10284, maskMove99), (EN.Certificate.SharedKeys.v13476, maskMove45), (EN.Certificate.SharedKeys.v11212, maskMove55), (EN.Certificate.SharedKeys.v13982, maskMove46), (EN.Certificate.SharedKeys.v14660, maskMove98), (EN.Certificate.SharedKeys.v14850, maskMove47), (EN.Certificate.SharedKeys.v14865, maskMove56), (EN.Certificate.SharedKeys.v15100, maskMove48)]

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

end EN.Certificate.ReplayDegreeRows.Rows05904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05920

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
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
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
  witness := ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩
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
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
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
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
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
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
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
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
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
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2045855) 33554432, #[(⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02712, maskMove0), (EN.Certificate.SharedKeys.v08330, maskMove1), (EN.Certificate.SharedKeys.v09945, maskMove2), (EN.Certificate.SharedKeys.v10040, maskMove3), (EN.Certificate.SharedKeys.v13120, maskMove4), (EN.Certificate.SharedKeys.v10351, maskMove5), (EN.Certificate.SharedKeys.v11188, maskMove6), (EN.Certificate.SharedKeys.v13577, maskMove7), (EN.Certificate.SharedKeys.v13951, maskMove8), (EN.Certificate.SharedKeys.v10284, maskMove9), (EN.Certificate.SharedKeys.v13476, maskMove10), (EN.Certificate.SharedKeys.v11212, maskMove11), (EN.Certificate.SharedKeys.v13982, maskMove12), (EN.Certificate.SharedKeys.v14660, maskMove13), (EN.Certificate.SharedKeys.v14850, maskMove14), (EN.Certificate.SharedKeys.v14865, maskMove15), (EN.Certificate.SharedKeys.v15100, maskMove16)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-119795) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05580, maskMove17), (EN.Certificate.SharedKeys.v16359, maskMove18), (EN.Certificate.SharedKeys.v17147, maskMove19), (EN.Certificate.SharedKeys.v17183, maskMove20), (EN.Certificate.SharedKeys.v18762, maskMove21), (EN.Certificate.SharedKeys.v18257, maskMove22), (EN.Certificate.SharedKeys.v19161, maskMove23), (EN.Certificate.SharedKeys.v22371, maskMove24), (EN.Certificate.SharedKeys.v23039, maskMove25), (EN.Certificate.SharedKeys.v18321, maskMove26), (EN.Certificate.SharedKeys.v22416, maskMove27), (EN.Certificate.SharedKeys.v19278, maskMove28), (EN.Certificate.SharedKeys.v23097, maskMove29), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v26245, maskMove31), (EN.Certificate.SharedKeys.v26352, maskMove32), (EN.Certificate.SharedKeys.v27150, maskMove33), (EN.Certificate.SharedKeys.v24582, maskMove34), (EN.Certificate.SharedKeys.v24957, maskMove35), (EN.Certificate.SharedKeys.v25006, maskMove36), (EN.Certificate.SharedKeys.v27352, maskMove37), (EN.Certificate.SharedKeys.v27581, maskMove38), (EN.Certificate.SharedKeys.v27897, maskMove39), (EN.Certificate.SharedKeys.v28617, maskMove40), (EN.Certificate.SharedKeys.v29301, maskMove41), (EN.Certificate.SharedKeys.v27667, maskMove42), (EN.Certificate.SharedKeys.v28745, maskMove43), (EN.Certificate.SharedKeys.v28001, maskMove44), (EN.Certificate.SharedKeys.v29453, maskMove45), (EN.Certificate.SharedKeys.v29783, maskMove46), (EN.Certificate.SharedKeys.v29969, maskMove47), (EN.Certificate.SharedKeys.v30056, maskMove48), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1680799) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05579, maskMove17), (EN.Certificate.SharedKeys.v16923, maskMove50), (EN.Certificate.SharedKeys.v17147, maskMove19), (EN.Certificate.SharedKeys.v18649, maskMove51), (EN.Certificate.SharedKeys.v18762, maskMove21), (EN.Certificate.SharedKeys.v18998, maskMove52), (EN.Certificate.SharedKeys.v19161, maskMove23), (EN.Certificate.SharedKeys.v22930, maskMove53), (EN.Certificate.SharedKeys.v23039, maskMove25), (EN.Certificate.SharedKeys.v22246, maskMove54), (EN.Certificate.SharedKeys.v22416, maskMove27), (EN.Certificate.SharedKeys.v22978, maskMove55), (EN.Certificate.SharedKeys.v23097, maskMove29), (EN.Certificate.SharedKeys.v26124, maskMove56), (EN.Certificate.SharedKeys.v26245, maskMove31), (EN.Certificate.SharedKeys.v27072, maskMove57), (EN.Certificate.SharedKeys.v27150, maskMove33), (EN.Certificate.SharedKeys.v24880, maskMove58), (EN.Certificate.SharedKeys.v24957, maskMove35), (EN.Certificate.SharedKeys.v27317, maskMove59), (EN.Certificate.SharedKeys.v27352, maskMove37), (EN.Certificate.SharedKeys.v27796, maskMove60), (EN.Certificate.SharedKeys.v27897, maskMove39), (EN.Certificate.SharedKeys.v29223, maskMove61), (EN.Certificate.SharedKeys.v29301, maskMove41), (EN.Certificate.SharedKeys.v28679, maskMove62), (EN.Certificate.SharedKeys.v28745, maskMove43), (EN.Certificate.SharedKeys.v29375, maskMove63), (EN.Certificate.SharedKeys.v29453, maskMove45), (EN.Certificate.SharedKeys.v29923, maskMove64), (EN.Certificate.SharedKeys.v29969, maskMove47), (EN.Certificate.SharedKeys.v30129, maskMove65), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (3824333) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05578, maskMove17), (EN.Certificate.SharedKeys.v16951, maskMove66), (EN.Certificate.SharedKeys.v17183, maskMove20), (EN.Certificate.SharedKeys.v18649, maskMove51), (EN.Certificate.SharedKeys.v18762, maskMove21), (EN.Certificate.SharedKeys.v22195, maskMove67), (EN.Certificate.SharedKeys.v22371, maskMove24), (EN.Certificate.SharedKeys.v22930, maskMove53), (EN.Certificate.SharedKeys.v23039, maskMove25), (EN.Certificate.SharedKeys.v19119, maskMove68), (EN.Certificate.SharedKeys.v19278, maskMove28), (EN.Certificate.SharedKeys.v22978, maskMove55), (EN.Certificate.SharedKeys.v23097, maskMove29), (EN.Certificate.SharedKeys.v26296, maskMove69), (EN.Certificate.SharedKeys.v26352, maskMove32), (EN.Certificate.SharedKeys.v27072, maskMove57), (EN.Certificate.SharedKeys.v27150, maskMove33), (EN.Certificate.SharedKeys.v24913, maskMove70), (EN.Certificate.SharedKeys.v25006, maskMove36), (EN.Certificate.SharedKeys.v27317, maskMove59), (EN.Certificate.SharedKeys.v27352, maskMove37), (EN.Certificate.SharedKeys.v28551, maskMove71), (EN.Certificate.SharedKeys.v28617, maskMove40), (EN.Certificate.SharedKeys.v29223, maskMove61), (EN.Certificate.SharedKeys.v29301, maskMove41), (EN.Certificate.SharedKeys.v27950, maskMove72), (EN.Certificate.SharedKeys.v28001, maskMove44), (EN.Certificate.SharedKeys.v29375, maskMove63), (EN.Certificate.SharedKeys.v29453, maskMove45), (EN.Certificate.SharedKeys.v30013, maskMove73), (EN.Certificate.SharedKeys.v30056, maskMove48), (EN.Certificate.SharedKeys.v30129, maskMove65), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2485111) 67108864, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05577, maskMove17), (EN.Certificate.SharedKeys.v18023, maskMove74), (EN.Certificate.SharedKeys.v18257, maskMove22), (EN.Certificate.SharedKeys.v18998, maskMove52), (EN.Certificate.SharedKeys.v19161, maskMove23), (EN.Certificate.SharedKeys.v22195, maskMove67), (EN.Certificate.SharedKeys.v22371, maskMove24), (EN.Certificate.SharedKeys.v22930, maskMove53), (EN.Certificate.SharedKeys.v23039, maskMove25), (EN.Certificate.SharedKeys.v25644, maskMove75), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v26124, maskMove56), (EN.Certificate.SharedKeys.v26245, maskMove31), (EN.Certificate.SharedKeys.v26296, maskMove69), (EN.Certificate.SharedKeys.v26352, maskMove32), (EN.Certificate.SharedKeys.v27072, maskMove57), (EN.Certificate.SharedKeys.v27150, maskMove33), (EN.Certificate.SharedKeys.v27481, maskMove76), (EN.Certificate.SharedKeys.v27581, maskMove38), (EN.Certificate.SharedKeys.v27796, maskMove60), (EN.Certificate.SharedKeys.v27897, maskMove39), (EN.Certificate.SharedKeys.v28551, maskMove71), (EN.Certificate.SharedKeys.v28617, maskMove40), (EN.Certificate.SharedKeys.v29223, maskMove61), (EN.Certificate.SharedKeys.v29301, maskMove41), (EN.Certificate.SharedKeys.v29717, maskMove77), (EN.Certificate.SharedKeys.v29783, maskMove46), (EN.Certificate.SharedKeys.v29923, maskMove64), (EN.Certificate.SharedKeys.v29969, maskMove47), (EN.Certificate.SharedKeys.v30013, maskMove73), (EN.Certificate.SharedKeys.v30056, maskMove48), (EN.Certificate.SharedKeys.v30129, maskMove65), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-410807) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05576, maskMove17), (EN.Certificate.SharedKeys.v18103, maskMove78), (EN.Certificate.SharedKeys.v18321, maskMove26), (EN.Certificate.SharedKeys.v22246, maskMove54), (EN.Certificate.SharedKeys.v22416, maskMove27), (EN.Certificate.SharedKeys.v19119, maskMove68), (EN.Certificate.SharedKeys.v19278, maskMove28), (EN.Certificate.SharedKeys.v22978, maskMove55), (EN.Certificate.SharedKeys.v23097, maskMove29), (EN.Certificate.SharedKeys.v25644, maskMove75), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v26124, maskMove56), (EN.Certificate.SharedKeys.v26245, maskMove31), (EN.Certificate.SharedKeys.v26296, maskMove69), (EN.Certificate.SharedKeys.v26352, maskMove32), (EN.Certificate.SharedKeys.v27072, maskMove57), (EN.Certificate.SharedKeys.v27150, maskMove33), (EN.Certificate.SharedKeys.v27624, maskMove79), (EN.Certificate.SharedKeys.v27667, maskMove42), (EN.Certificate.SharedKeys.v28679, maskMove62), (EN.Certificate.SharedKeys.v28745, maskMove43), (EN.Certificate.SharedKeys.v27950, maskMove72), (EN.Certificate.SharedKeys.v28001, maskMove44), (EN.Certificate.SharedKeys.v29375, maskMove63), (EN.Certificate.SharedKeys.v29453, maskMove45), (EN.Certificate.SharedKeys.v29717, maskMove77), (EN.Certificate.SharedKeys.v29783, maskMove46), (EN.Certificate.SharedKeys.v29923, maskMove64), (EN.Certificate.SharedKeys.v29969, maskMove47), (EN.Certificate.SharedKeys.v30013, maskMove73), (EN.Certificate.SharedKeys.v30056, maskMove48), (EN.Certificate.SharedKeys.v30129, maskMove65), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1720629) 33554432, #[(⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05575, maskMove17), (EN.Certificate.SharedKeys.v24499, maskMove80), (EN.Certificate.SharedKeys.v24582, maskMove34), (EN.Certificate.SharedKeys.v24880, maskMove58), (EN.Certificate.SharedKeys.v24957, maskMove35), (EN.Certificate.SharedKeys.v24913, maskMove70), (EN.Certificate.SharedKeys.v25006, maskMove36), (EN.Certificate.SharedKeys.v27317, maskMove59), (EN.Certificate.SharedKeys.v27352, maskMove37), (EN.Certificate.SharedKeys.v27481, maskMove76), (EN.Certificate.SharedKeys.v27581, maskMove38), (EN.Certificate.SharedKeys.v27796, maskMove60), (EN.Certificate.SharedKeys.v27897, maskMove39), (EN.Certificate.SharedKeys.v28551, maskMove71), (EN.Certificate.SharedKeys.v28617, maskMove40), (EN.Certificate.SharedKeys.v29223, maskMove61), (EN.Certificate.SharedKeys.v29301, maskMove41), (EN.Certificate.SharedKeys.v27624, maskMove79), (EN.Certificate.SharedKeys.v27667, maskMove42), (EN.Certificate.SharedKeys.v28679, maskMove62), (EN.Certificate.SharedKeys.v28745, maskMove43), (EN.Certificate.SharedKeys.v27950, maskMove72), (EN.Certificate.SharedKeys.v28001, maskMove44), (EN.Certificate.SharedKeys.v29375, maskMove63), (EN.Certificate.SharedKeys.v29453, maskMove45), (EN.Certificate.SharedKeys.v29717, maskMove77), (EN.Certificate.SharedKeys.v29783, maskMove46), (EN.Certificate.SharedKeys.v29923, maskMove64), (EN.Certificate.SharedKeys.v29969, maskMove47), (EN.Certificate.SharedKeys.v30013, maskMove73), (EN.Certificate.SharedKeys.v30056, maskMove48), (EN.Certificate.SharedKeys.v30129, maskMove65), (EN.Certificate.SharedKeys.v30220, maskMove49)]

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
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (370909) 33554432, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02737, maskMove0), (EN.Certificate.SharedKeys.v05587, maskMove17), (EN.Certificate.SharedKeys.v07684, maskMove81), (EN.Certificate.SharedKeys.v07754, maskMove82), (EN.Certificate.SharedKeys.v10585, maskMove83), (EN.Certificate.SharedKeys.v09672, maskMove84), (EN.Certificate.SharedKeys.v10689, maskMove85), (EN.Certificate.SharedKeys.v12934, maskMove86), (EN.Certificate.SharedKeys.v13775, maskMove87), (EN.Certificate.SharedKeys.v09805, maskMove2), (EN.Certificate.SharedKeys.v13061, maskMove4), (EN.Certificate.SharedKeys.v11081, maskMove6), (EN.Certificate.SharedKeys.v13900, maskMove8), (EN.Certificate.SharedKeys.v13603, maskMove10), (EN.Certificate.SharedKeys.v14042, maskMove12), (EN.Certificate.SharedKeys.v14786, maskMove14), (EN.Certificate.SharedKeys.v15107, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1057641) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02736, maskMove0), (EN.Certificate.SharedKeys.v05670, maskMove88), (EN.Certificate.SharedKeys.v07684, maskMove81), (EN.Certificate.SharedKeys.v09737, maskMove89), (EN.Certificate.SharedKeys.v10585, maskMove83), (EN.Certificate.SharedKeys.v07864, maskMove90), (EN.Certificate.SharedKeys.v10689, maskMove85), (EN.Certificate.SharedKeys.v12989, maskMove91), (EN.Certificate.SharedKeys.v13775, maskMove87), (EN.Certificate.SharedKeys.v09984, maskMove3), (EN.Certificate.SharedKeys.v13061, maskMove4), (EN.Certificate.SharedKeys.v13525, maskMove92), (EN.Certificate.SharedKeys.v13900, maskMove8), (EN.Certificate.SharedKeys.v11246, maskMove11), (EN.Certificate.SharedKeys.v14042, maskMove12), (EN.Certificate.SharedKeys.v14873, maskMove93), (EN.Certificate.SharedKeys.v15107, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2073067) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02735, maskMove0), (EN.Certificate.SharedKeys.v06366, maskMove94), (EN.Certificate.SharedKeys.v07754, maskMove82), (EN.Certificate.SharedKeys.v09737, maskMove89), (EN.Certificate.SharedKeys.v10585, maskMove83), (EN.Certificate.SharedKeys.v12572, maskMove95), (EN.Certificate.SharedKeys.v12934, maskMove86), (EN.Certificate.SharedKeys.v12989, maskMove91), (EN.Certificate.SharedKeys.v13775, maskMove87), (EN.Certificate.SharedKeys.v10357, maskMove5), (EN.Certificate.SharedKeys.v11081, maskMove6), (EN.Certificate.SharedKeys.v13525, maskMove92), (EN.Certificate.SharedKeys.v13900, maskMove8), (EN.Certificate.SharedKeys.v14652, maskMove96), (EN.Certificate.SharedKeys.v14786, maskMove14), (EN.Certificate.SharedKeys.v14873, maskMove93), (EN.Certificate.SharedKeys.v15107, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1764935) 67108864, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02734, maskMove0), (EN.Certificate.SharedKeys.v06400, maskMove97), (EN.Certificate.SharedKeys.v09672, maskMove84), (EN.Certificate.SharedKeys.v07864, maskMove90), (EN.Certificate.SharedKeys.v10689, maskMove85), (EN.Certificate.SharedKeys.v12572, maskMove95), (EN.Certificate.SharedKeys.v12934, maskMove86), (EN.Certificate.SharedKeys.v12989, maskMove91), (EN.Certificate.SharedKeys.v13775, maskMove87), (EN.Certificate.SharedKeys.v10376, maskMove9), (EN.Certificate.SharedKeys.v13603, maskMove10), (EN.Certificate.SharedKeys.v11246, maskMove11), (EN.Certificate.SharedKeys.v14042, maskMove12), (EN.Certificate.SharedKeys.v14652, maskMove96), (EN.Certificate.SharedKeys.v14786, maskMove14), (EN.Certificate.SharedKeys.v14873, maskMove93), (EN.Certificate.SharedKeys.v15107, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (334205) 33554432, #[(⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02733, maskMove0), (EN.Certificate.SharedKeys.v08232, maskMove1), (EN.Certificate.SharedKeys.v09805, maskMove2), (EN.Certificate.SharedKeys.v09984, maskMove3), (EN.Certificate.SharedKeys.v13061, maskMove4), (EN.Certificate.SharedKeys.v10357, maskMove5), (EN.Certificate.SharedKeys.v11081, maskMove6), (EN.Certificate.SharedKeys.v13525, maskMove92), (EN.Certificate.SharedKeys.v13900, maskMove8), (EN.Certificate.SharedKeys.v10376, maskMove9), (EN.Certificate.SharedKeys.v13603, maskMove10), (EN.Certificate.SharedKeys.v11246, maskMove11), (EN.Certificate.SharedKeys.v14042, maskMove12), (EN.Certificate.SharedKeys.v14652, maskMove96), (EN.Certificate.SharedKeys.v14786, maskMove14), (EN.Certificate.SharedKeys.v14873, maskMove93), (EN.Certificate.SharedKeys.v15107, maskMove16)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1045077) 67108864, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05587, maskMove17), (EN.Certificate.SharedKeys.v16360, maskMove18), (EN.Certificate.SharedKeys.v17148, maskMove19), (EN.Certificate.SharedKeys.v17173, maskMove20), (EN.Certificate.SharedKeys.v18763, maskMove21), (EN.Certificate.SharedKeys.v18261, maskMove22), (EN.Certificate.SharedKeys.v19170, maskMove23), (EN.Certificate.SharedKeys.v22374, maskMove24), (EN.Certificate.SharedKeys.v23040, maskMove25), (EN.Certificate.SharedKeys.v18298, maskMove26), (EN.Certificate.SharedKeys.v22404, maskMove27), (EN.Certificate.SharedKeys.v19259, maskMove28), (EN.Certificate.SharedKeys.v23087, maskMove29), (EN.Certificate.SharedKeys.v25705, maskMove30), (EN.Certificate.SharedKeys.v26246, maskMove31), (EN.Certificate.SharedKeys.v26337, maskMove32), (EN.Certificate.SharedKeys.v27151, maskMove33), (EN.Certificate.SharedKeys.v24584, maskMove34), (EN.Certificate.SharedKeys.v24965, maskMove35), (EN.Certificate.SharedKeys.v24996, maskMove98), (EN.Certificate.SharedKeys.v27353, maskMove99), (EN.Certificate.SharedKeys.v27589, maskMove38), (EN.Certificate.SharedKeys.v27906, maskMove39), (EN.Certificate.SharedKeys.v28618, maskMove40), (EN.Certificate.SharedKeys.v29302, maskMove41), (EN.Certificate.SharedKeys.v27654, maskMove42), (EN.Certificate.SharedKeys.v28730, maskMove43), (EN.Certificate.SharedKeys.v27986, maskMove44), (EN.Certificate.SharedKeys.v29436, maskMove45), (EN.Certificate.SharedKeys.v29784, maskMove46), (EN.Certificate.SharedKeys.v29970, maskMove47), (EN.Certificate.SharedKeys.v30042, maskMove48), (EN.Certificate.SharedKeys.v30221, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-62239) 67108864, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05586, maskMove17), (EN.Certificate.SharedKeys.v16924, maskMove50), (EN.Certificate.SharedKeys.v17148, maskMove19), (EN.Certificate.SharedKeys.v18650, maskMove51), (EN.Certificate.SharedKeys.v18763, maskMove21), (EN.Certificate.SharedKeys.v18999, maskMove52), (EN.Certificate.SharedKeys.v19170, maskMove23), (EN.Certificate.SharedKeys.v22931, maskMove53), (EN.Certificate.SharedKeys.v23040, maskMove25), (EN.Certificate.SharedKeys.v22235, maskMove54), (EN.Certificate.SharedKeys.v22404, maskMove27), (EN.Certificate.SharedKeys.v22965, maskMove55), (EN.Certificate.SharedKeys.v23087, maskMove29), (EN.Certificate.SharedKeys.v26125, maskMove56), (EN.Certificate.SharedKeys.v26246, maskMove31), (EN.Certificate.SharedKeys.v27073, maskMove57), (EN.Certificate.SharedKeys.v27151, maskMove33), (EN.Certificate.SharedKeys.v24881, maskMove100), (EN.Certificate.SharedKeys.v24965, maskMove35), (EN.Certificate.SharedKeys.v27318, maskMove101), (EN.Certificate.SharedKeys.v27353, maskMove99), (EN.Certificate.SharedKeys.v27804, maskMove60), (EN.Certificate.SharedKeys.v27906, maskMove39), (EN.Certificate.SharedKeys.v29224, maskMove61), (EN.Certificate.SharedKeys.v29302, maskMove41), (EN.Certificate.SharedKeys.v28664, maskMove62), (EN.Certificate.SharedKeys.v28730, maskMove43), (EN.Certificate.SharedKeys.v29358, maskMove63), (EN.Certificate.SharedKeys.v29436, maskMove45), (EN.Certificate.SharedKeys.v29924, maskMove64), (EN.Certificate.SharedKeys.v29970, maskMove47), (EN.Certificate.SharedKeys.v30130, maskMove65), (EN.Certificate.SharedKeys.v30221, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-256195) 16777216, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05585, maskMove17), (EN.Certificate.SharedKeys.v16941, maskMove66), (EN.Certificate.SharedKeys.v17173, maskMove20), (EN.Certificate.SharedKeys.v18650, maskMove51), (EN.Certificate.SharedKeys.v18763, maskMove21), (EN.Certificate.SharedKeys.v22198, maskMove67), (EN.Certificate.SharedKeys.v22374, maskMove24), (EN.Certificate.SharedKeys.v22931, maskMove53), (EN.Certificate.SharedKeys.v23040, maskMove25), (EN.Certificate.SharedKeys.v19098, maskMove68), (EN.Certificate.SharedKeys.v19259, maskMove28), (EN.Certificate.SharedKeys.v22965, maskMove55), (EN.Certificate.SharedKeys.v23087, maskMove29), (EN.Certificate.SharedKeys.v26282, maskMove69), (EN.Certificate.SharedKeys.v26337, maskMove32), (EN.Certificate.SharedKeys.v27073, maskMove57), (EN.Certificate.SharedKeys.v27151, maskMove33), (EN.Certificate.SharedKeys.v24903, maskMove70), (EN.Certificate.SharedKeys.v24996, maskMove98), (EN.Certificate.SharedKeys.v27318, maskMove101), (EN.Certificate.SharedKeys.v27353, maskMove99), (EN.Certificate.SharedKeys.v28552, maskMove71), (EN.Certificate.SharedKeys.v28618, maskMove40), (EN.Certificate.SharedKeys.v29224, maskMove61), (EN.Certificate.SharedKeys.v29302, maskMove41), (EN.Certificate.SharedKeys.v27934, maskMove102), (EN.Certificate.SharedKeys.v27986, maskMove44), (EN.Certificate.SharedKeys.v29358, maskMove63), (EN.Certificate.SharedKeys.v29436, maskMove45), (EN.Certificate.SharedKeys.v29999, maskMove73), (EN.Certificate.SharedKeys.v30042, maskMove48), (EN.Certificate.SharedKeys.v30130, maskMove65), (EN.Certificate.SharedKeys.v30221, maskMove49)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-42485) 16777216, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05584, maskMove17), (EN.Certificate.SharedKeys.v18034, maskMove74), (EN.Certificate.SharedKeys.v18261, maskMove22), (EN.Certificate.SharedKeys.v18999, maskMove52), (EN.Certificate.SharedKeys.v19170, maskMove23), (EN.Certificate.SharedKeys.v22198, maskMove67), (EN.Certificate.SharedKeys.v22374, maskMove24), (EN.Certificate.SharedKeys.v22931, maskMove53), (EN.Certificate.SharedKeys.v23040, maskMove25), (EN.Certificate.SharedKeys.v25647, maskMove75), (EN.Certificate.SharedKeys.v25705, maskMove30), (EN.Certificate.SharedKeys.v26125, maskMove56), (EN.Certificate.SharedKeys.v26246, maskMove31), (EN.Certificate.SharedKeys.v26282, maskMove69), (EN.Certificate.SharedKeys.v26337, maskMove32), (EN.Certificate.SharedKeys.v27073, maskMove57), (EN.Certificate.SharedKeys.v27151, maskMove33), (EN.Certificate.SharedKeys.v27489, maskMove76), (EN.Certificate.SharedKeys.v27589, maskMove38), (EN.Certificate.SharedKeys.v27804, maskMove60), (EN.Certificate.SharedKeys.v27906, maskMove39), (EN.Certificate.SharedKeys.v28552, maskMove71), (EN.Certificate.SharedKeys.v28618, maskMove40), (EN.Certificate.SharedKeys.v29224, maskMove61), (EN.Certificate.SharedKeys.v29302, maskMove41), (EN.Certificate.SharedKeys.v29718, maskMove77), (EN.Certificate.SharedKeys.v29784, maskMove46), (EN.Certificate.SharedKeys.v29924, maskMove64), (EN.Certificate.SharedKeys.v29970, maskMove47), (EN.Certificate.SharedKeys.v29999, maskMove73), (EN.Certificate.SharedKeys.v30042, maskMove48), (EN.Certificate.SharedKeys.v30130, maskMove65), (EN.Certificate.SharedKeys.v30221, maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows05920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05936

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
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 149885
  destination := 39549
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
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
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[4, 3, 2, 1, 0, 5], #[4, 3, 2, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-107793) 67108864, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05583, maskMove0), (EN.Certificate.SharedKeys.v18083, maskMove1), (EN.Certificate.SharedKeys.v18298, maskMove2), (EN.Certificate.SharedKeys.v22235, maskMove3), (EN.Certificate.SharedKeys.v22404, maskMove4), (EN.Certificate.SharedKeys.v19098, maskMove5), (EN.Certificate.SharedKeys.v19259, maskMove6), (EN.Certificate.SharedKeys.v22965, maskMove7), (EN.Certificate.SharedKeys.v23087, maskMove8), (EN.Certificate.SharedKeys.v25647, maskMove9), (EN.Certificate.SharedKeys.v25705, maskMove10), (EN.Certificate.SharedKeys.v26125, maskMove11), (EN.Certificate.SharedKeys.v26246, maskMove12), (EN.Certificate.SharedKeys.v26282, maskMove13), (EN.Certificate.SharedKeys.v26337, maskMove14), (EN.Certificate.SharedKeys.v27073, maskMove15), (EN.Certificate.SharedKeys.v27151, maskMove16), (EN.Certificate.SharedKeys.v27610, maskMove17), (EN.Certificate.SharedKeys.v27654, maskMove18), (EN.Certificate.SharedKeys.v28664, maskMove19), (EN.Certificate.SharedKeys.v28730, maskMove20), (EN.Certificate.SharedKeys.v27934, maskMove21), (EN.Certificate.SharedKeys.v27986, maskMove22), (EN.Certificate.SharedKeys.v29358, maskMove23), (EN.Certificate.SharedKeys.v29436, maskMove24), (EN.Certificate.SharedKeys.v29718, maskMove25), (EN.Certificate.SharedKeys.v29784, maskMove26), (EN.Certificate.SharedKeys.v29924, maskMove27), (EN.Certificate.SharedKeys.v29970, maskMove28), (EN.Certificate.SharedKeys.v29999, maskMove29), (EN.Certificate.SharedKeys.v30042, maskMove30), (EN.Certificate.SharedKeys.v30130, maskMove31), (EN.Certificate.SharedKeys.v30221, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-666931) 33554432, #[(⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05582, maskMove0), (EN.Certificate.SharedKeys.v24501, maskMove33), (EN.Certificate.SharedKeys.v24584, maskMove34), (EN.Certificate.SharedKeys.v24881, maskMove35), (EN.Certificate.SharedKeys.v24965, maskMove36), (EN.Certificate.SharedKeys.v24903, maskMove37), (EN.Certificate.SharedKeys.v24996, maskMove38), (EN.Certificate.SharedKeys.v27318, maskMove39), (EN.Certificate.SharedKeys.v27353, maskMove40), (EN.Certificate.SharedKeys.v27489, maskMove41), (EN.Certificate.SharedKeys.v27589, maskMove42), (EN.Certificate.SharedKeys.v27804, maskMove43), (EN.Certificate.SharedKeys.v27906, maskMove44), (EN.Certificate.SharedKeys.v28552, maskMove45), (EN.Certificate.SharedKeys.v28618, maskMove46), (EN.Certificate.SharedKeys.v29224, maskMove47), (EN.Certificate.SharedKeys.v29302, maskMove48), (EN.Certificate.SharedKeys.v27610, maskMove17), (EN.Certificate.SharedKeys.v27654, maskMove18), (EN.Certificate.SharedKeys.v28664, maskMove19), (EN.Certificate.SharedKeys.v28730, maskMove20), (EN.Certificate.SharedKeys.v27934, maskMove21), (EN.Certificate.SharedKeys.v27986, maskMove22), (EN.Certificate.SharedKeys.v29358, maskMove23), (EN.Certificate.SharedKeys.v29436, maskMove24), (EN.Certificate.SharedKeys.v29718, maskMove25), (EN.Certificate.SharedKeys.v29784, maskMove26), (EN.Certificate.SharedKeys.v29924, maskMove27), (EN.Certificate.SharedKeys.v29970, maskMove28), (EN.Certificate.SharedKeys.v29999, maskMove29), (EN.Certificate.SharedKeys.v30042, maskMove30), (EN.Certificate.SharedKeys.v30130, maskMove31), (EN.Certificate.SharedKeys.v30221, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-372333) 16777216, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05594, maskMove0), (EN.Certificate.SharedKeys.v16361, maskMove49), (EN.Certificate.SharedKeys.v17150, maskMove50), (EN.Certificate.SharedKeys.v17175, maskMove51), (EN.Certificate.SharedKeys.v18764, maskMove52), (EN.Certificate.SharedKeys.v18263, maskMove53), (EN.Certificate.SharedKeys.v19171, maskMove54), (EN.Certificate.SharedKeys.v22375, maskMove55), (EN.Certificate.SharedKeys.v23041, maskMove56), (EN.Certificate.SharedKeys.v18302, maskMove2), (EN.Certificate.SharedKeys.v22407, maskMove4), (EN.Certificate.SharedKeys.v19262, maskMove6), (EN.Certificate.SharedKeys.v23089, maskMove8), (EN.Certificate.SharedKeys.v25707, maskMove10), (EN.Certificate.SharedKeys.v26247, maskMove12), (EN.Certificate.SharedKeys.v26339, maskMove14), (EN.Certificate.SharedKeys.v27152, maskMove16), (EN.Certificate.SharedKeys.v24573, maskMove34), (EN.Certificate.SharedKeys.v24959, maskMove36), (EN.Certificate.SharedKeys.v24997, maskMove57), (EN.Certificate.SharedKeys.v27354, maskMove58), (EN.Certificate.SharedKeys.v27583, maskMove42), (EN.Certificate.SharedKeys.v27899, maskMove44), (EN.Certificate.SharedKeys.v28619, maskMove46), (EN.Certificate.SharedKeys.v29303, maskMove48), (EN.Certificate.SharedKeys.v27656, maskMove18), (EN.Certificate.SharedKeys.v28732, maskMove20), (EN.Certificate.SharedKeys.v27988, maskMove22), (EN.Certificate.SharedKeys.v29438, maskMove24), (EN.Certificate.SharedKeys.v29785, maskMove26), (EN.Certificate.SharedKeys.v29971, maskMove28), (EN.Certificate.SharedKeys.v30044, maskMove30), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (751393) 67108864, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05593, maskMove0), (EN.Certificate.SharedKeys.v16925, maskMove59), (EN.Certificate.SharedKeys.v17150, maskMove50), (EN.Certificate.SharedKeys.v18651, maskMove60), (EN.Certificate.SharedKeys.v18764, maskMove52), (EN.Certificate.SharedKeys.v19000, maskMove61), (EN.Certificate.SharedKeys.v19171, maskMove54), (EN.Certificate.SharedKeys.v22932, maskMove62), (EN.Certificate.SharedKeys.v23041, maskMove56), (EN.Certificate.SharedKeys.v22237, maskMove3), (EN.Certificate.SharedKeys.v22407, maskMove4), (EN.Certificate.SharedKeys.v22967, maskMove7), (EN.Certificate.SharedKeys.v23089, maskMove8), (EN.Certificate.SharedKeys.v26126, maskMove11), (EN.Certificate.SharedKeys.v26247, maskMove12), (EN.Certificate.SharedKeys.v27074, maskMove15), (EN.Certificate.SharedKeys.v27152, maskMove16), (EN.Certificate.SharedKeys.v24875, maskMove35), (EN.Certificate.SharedKeys.v24959, maskMove36), (EN.Certificate.SharedKeys.v27311, maskMove39), (EN.Certificate.SharedKeys.v27354, maskMove58), (EN.Certificate.SharedKeys.v27798, maskMove43), (EN.Certificate.SharedKeys.v27899, maskMove44), (EN.Certificate.SharedKeys.v29225, maskMove47), (EN.Certificate.SharedKeys.v29303, maskMove48), (EN.Certificate.SharedKeys.v28666, maskMove19), (EN.Certificate.SharedKeys.v28732, maskMove20), (EN.Certificate.SharedKeys.v29360, maskMove23), (EN.Certificate.SharedKeys.v29438, maskMove24), (EN.Certificate.SharedKeys.v29925, maskMove27), (EN.Certificate.SharedKeys.v29971, maskMove28), (EN.Certificate.SharedKeys.v30131, maskMove31), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2222551) 67108864, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05592, maskMove0), (EN.Certificate.SharedKeys.v16943, maskMove63), (EN.Certificate.SharedKeys.v17175, maskMove51), (EN.Certificate.SharedKeys.v18651, maskMove60), (EN.Certificate.SharedKeys.v18764, maskMove52), (EN.Certificate.SharedKeys.v22199, maskMove64), (EN.Certificate.SharedKeys.v22375, maskMove55), (EN.Certificate.SharedKeys.v22932, maskMove62), (EN.Certificate.SharedKeys.v23041, maskMove56), (EN.Certificate.SharedKeys.v19101, maskMove5), (EN.Certificate.SharedKeys.v19262, maskMove6), (EN.Certificate.SharedKeys.v22967, maskMove7), (EN.Certificate.SharedKeys.v23089, maskMove8), (EN.Certificate.SharedKeys.v26285, maskMove13), (EN.Certificate.SharedKeys.v26339, maskMove14), (EN.Certificate.SharedKeys.v27074, maskMove15), (EN.Certificate.SharedKeys.v27152, maskMove16), (EN.Certificate.SharedKeys.v24896, maskMove37), (EN.Certificate.SharedKeys.v24997, maskMove57), (EN.Certificate.SharedKeys.v27311, maskMove39), (EN.Certificate.SharedKeys.v27354, maskMove58), (EN.Certificate.SharedKeys.v28553, maskMove45), (EN.Certificate.SharedKeys.v28619, maskMove46), (EN.Certificate.SharedKeys.v29225, maskMove47), (EN.Certificate.SharedKeys.v29303, maskMove48), (EN.Certificate.SharedKeys.v27936, maskMove21), (EN.Certificate.SharedKeys.v27988, maskMove22), (EN.Certificate.SharedKeys.v29360, maskMove23), (EN.Certificate.SharedKeys.v29438, maskMove24), (EN.Certificate.SharedKeys.v30001, maskMove29), (EN.Certificate.SharedKeys.v30044, maskMove30), (EN.Certificate.SharedKeys.v30131, maskMove31), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (60807) 16777216, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05591, maskMove0), (EN.Certificate.SharedKeys.v18035, maskMove65), (EN.Certificate.SharedKeys.v18263, maskMove53), (EN.Certificate.SharedKeys.v19000, maskMove61), (EN.Certificate.SharedKeys.v19171, maskMove54), (EN.Certificate.SharedKeys.v22199, maskMove64), (EN.Certificate.SharedKeys.v22375, maskMove55), (EN.Certificate.SharedKeys.v22932, maskMove62), (EN.Certificate.SharedKeys.v23041, maskMove56), (EN.Certificate.SharedKeys.v25649, maskMove9), (EN.Certificate.SharedKeys.v25707, maskMove10), (EN.Certificate.SharedKeys.v26126, maskMove11), (EN.Certificate.SharedKeys.v26247, maskMove12), (EN.Certificate.SharedKeys.v26285, maskMove13), (EN.Certificate.SharedKeys.v26339, maskMove14), (EN.Certificate.SharedKeys.v27074, maskMove15), (EN.Certificate.SharedKeys.v27152, maskMove16), (EN.Certificate.SharedKeys.v27483, maskMove41), (EN.Certificate.SharedKeys.v27583, maskMove42), (EN.Certificate.SharedKeys.v27798, maskMove43), (EN.Certificate.SharedKeys.v27899, maskMove44), (EN.Certificate.SharedKeys.v28553, maskMove45), (EN.Certificate.SharedKeys.v28619, maskMove46), (EN.Certificate.SharedKeys.v29225, maskMove47), (EN.Certificate.SharedKeys.v29303, maskMove48), (EN.Certificate.SharedKeys.v29719, maskMove25), (EN.Certificate.SharedKeys.v29785, maskMove26), (EN.Certificate.SharedKeys.v29925, maskMove27), (EN.Certificate.SharedKeys.v29971, maskMove28), (EN.Certificate.SharedKeys.v30001, maskMove29), (EN.Certificate.SharedKeys.v30044, maskMove30), (EN.Certificate.SharedKeys.v30131, maskMove31), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1693913) 67108864, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05590, maskMove0), (EN.Certificate.SharedKeys.v18086, maskMove1), (EN.Certificate.SharedKeys.v18302, maskMove2), (EN.Certificate.SharedKeys.v22237, maskMove3), (EN.Certificate.SharedKeys.v22407, maskMove4), (EN.Certificate.SharedKeys.v19101, maskMove5), (EN.Certificate.SharedKeys.v19262, maskMove6), (EN.Certificate.SharedKeys.v22967, maskMove7), (EN.Certificate.SharedKeys.v23089, maskMove8), (EN.Certificate.SharedKeys.v25649, maskMove9), (EN.Certificate.SharedKeys.v25707, maskMove10), (EN.Certificate.SharedKeys.v26126, maskMove11), (EN.Certificate.SharedKeys.v26247, maskMove12), (EN.Certificate.SharedKeys.v26285, maskMove13), (EN.Certificate.SharedKeys.v26339, maskMove14), (EN.Certificate.SharedKeys.v27074, maskMove15), (EN.Certificate.SharedKeys.v27152, maskMove16), (EN.Certificate.SharedKeys.v27612, maskMove17), (EN.Certificate.SharedKeys.v27656, maskMove18), (EN.Certificate.SharedKeys.v28666, maskMove19), (EN.Certificate.SharedKeys.v28732, maskMove20), (EN.Certificate.SharedKeys.v27936, maskMove21), (EN.Certificate.SharedKeys.v27988, maskMove22), (EN.Certificate.SharedKeys.v29360, maskMove23), (EN.Certificate.SharedKeys.v29438, maskMove24), (EN.Certificate.SharedKeys.v29719, maskMove25), (EN.Certificate.SharedKeys.v29785, maskMove26), (EN.Certificate.SharedKeys.v29925, maskMove27), (EN.Certificate.SharedKeys.v29971, maskMove28), (EN.Certificate.SharedKeys.v30001, maskMove29), (EN.Certificate.SharedKeys.v30044, maskMove30), (EN.Certificate.SharedKeys.v30131, maskMove31), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-118729) 33554432, #[(⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05589, maskMove0), (EN.Certificate.SharedKeys.v24490, maskMove33), (EN.Certificate.SharedKeys.v24573, maskMove34), (EN.Certificate.SharedKeys.v24875, maskMove35), (EN.Certificate.SharedKeys.v24959, maskMove36), (EN.Certificate.SharedKeys.v24896, maskMove37), (EN.Certificate.SharedKeys.v24997, maskMove57), (EN.Certificate.SharedKeys.v27311, maskMove39), (EN.Certificate.SharedKeys.v27354, maskMove58), (EN.Certificate.SharedKeys.v27483, maskMove41), (EN.Certificate.SharedKeys.v27583, maskMove42), (EN.Certificate.SharedKeys.v27798, maskMove43), (EN.Certificate.SharedKeys.v27899, maskMove44), (EN.Certificate.SharedKeys.v28553, maskMove45), (EN.Certificate.SharedKeys.v28619, maskMove46), (EN.Certificate.SharedKeys.v29225, maskMove47), (EN.Certificate.SharedKeys.v29303, maskMove48), (EN.Certificate.SharedKeys.v27612, maskMove17), (EN.Certificate.SharedKeys.v27656, maskMove18), (EN.Certificate.SharedKeys.v28666, maskMove19), (EN.Certificate.SharedKeys.v28732, maskMove20), (EN.Certificate.SharedKeys.v27936, maskMove21), (EN.Certificate.SharedKeys.v27988, maskMove22), (EN.Certificate.SharedKeys.v29360, maskMove23), (EN.Certificate.SharedKeys.v29438, maskMove24), (EN.Certificate.SharedKeys.v29719, maskMove25), (EN.Certificate.SharedKeys.v29785, maskMove26), (EN.Certificate.SharedKeys.v29925, maskMove27), (EN.Certificate.SharedKeys.v29971, maskMove28), (EN.Certificate.SharedKeys.v30001, maskMove29), (EN.Certificate.SharedKeys.v30044, maskMove30), (EN.Certificate.SharedKeys.v30131, maskMove31), (EN.Certificate.SharedKeys.v30222, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1027521) 33554432, #[(⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02689, maskMove66), (EN.Certificate.SharedKeys.v05601, maskMove67), (EN.Certificate.SharedKeys.v07670, maskMove68), (EN.Certificate.SharedKeys.v09698, maskMove69), (EN.Certificate.SharedKeys.v10563, maskMove70), (EN.Certificate.SharedKeys.v07767, maskMove71), (EN.Certificate.SharedKeys.v10592, maskMove72), (EN.Certificate.SharedKeys.v12940, maskMove73), (EN.Certificate.SharedKeys.v13746, maskMove74), (EN.Certificate.SharedKeys.v09847, maskMove75), (EN.Certificate.SharedKeys.v13081, maskMove76), (EN.Certificate.SharedKeys.v13589, maskMove77), (EN.Certificate.SharedKeys.v13962, maskMove78), (EN.Certificate.SharedKeys.v11101, maskMove79), (EN.Certificate.SharedKeys.v13913, maskMove80), (EN.Certificate.SharedKeys.v14811, maskMove81), (EN.Certificate.SharedKeys.v15092, maskMove82)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (89009) 67108864, #[(⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02694, maskMove66), (EN.Certificate.SharedKeys.v05572, maskMove0), (EN.Certificate.SharedKeys.v07670, maskMove68), (EN.Certificate.SharedKeys.v07819, maskMove83), (EN.Certificate.SharedKeys.v10563, maskMove70), (EN.Certificate.SharedKeys.v09663, maskMove84), (EN.Certificate.SharedKeys.v10592, maskMove72), (EN.Certificate.SharedKeys.v12906, maskMove85), (EN.Certificate.SharedKeys.v13746, maskMove74), (EN.Certificate.SharedKeys.v09921, maskMove86), (EN.Certificate.SharedKeys.v13081, maskMove76), (EN.Certificate.SharedKeys.v11192, maskMove87), (EN.Certificate.SharedKeys.v13962, maskMove78), (EN.Certificate.SharedKeys.v13489, maskMove88), (EN.Certificate.SharedKeys.v13913, maskMove80), (EN.Certificate.SharedKeys.v14854, maskMove89), (EN.Certificate.SharedKeys.v15092, maskMove82)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-413713) 33554432, #[(⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02687, maskMove66), (EN.Certificate.SharedKeys.v06240, maskMove90), (EN.Certificate.SharedKeys.v09663, maskMove84), (EN.Certificate.SharedKeys.v07767, maskMove71), (EN.Certificate.SharedKeys.v10592, maskMove72), (EN.Certificate.SharedKeys.v12564, maskMove91), (EN.Certificate.SharedKeys.v12906, maskMove85), (EN.Certificate.SharedKeys.v12940, maskMove73), (EN.Certificate.SharedKeys.v13746, maskMove74), (EN.Certificate.SharedKeys.v10291, maskMove92), (EN.Certificate.SharedKeys.v13489, maskMove88), (EN.Certificate.SharedKeys.v11101, maskMove79), (EN.Certificate.SharedKeys.v13913, maskMove80), (EN.Certificate.SharedKeys.v14673, maskMove93), (EN.Certificate.SharedKeys.v14854, maskMove89), (EN.Certificate.SharedKeys.v14811, maskMove81), (EN.Certificate.SharedKeys.v15092, maskMove82)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3347219) 67108864, #[(⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02688, maskMove66), (EN.Certificate.SharedKeys.v06393, maskMove94), (EN.Certificate.SharedKeys.v07819, maskMove83), (EN.Certificate.SharedKeys.v09698, maskMove69), (EN.Certificate.SharedKeys.v10563, maskMove70), (EN.Certificate.SharedKeys.v12564, maskMove91), (EN.Certificate.SharedKeys.v12906, maskMove85), (EN.Certificate.SharedKeys.v12940, maskMove73), (EN.Certificate.SharedKeys.v13746, maskMove74), (EN.Certificate.SharedKeys.v10395, maskMove95), (EN.Certificate.SharedKeys.v11192, maskMove87), (EN.Certificate.SharedKeys.v13589, maskMove77), (EN.Certificate.SharedKeys.v13962, maskMove78), (EN.Certificate.SharedKeys.v14673, maskMove93), (EN.Certificate.SharedKeys.v14854, maskMove89), (EN.Certificate.SharedKeys.v14811, maskMove81), (EN.Certificate.SharedKeys.v15092, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-6760493) 67108864, #[(⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02686, maskMove66), (EN.Certificate.SharedKeys.v08265, maskMove96), (EN.Certificate.SharedKeys.v09921, maskMove86), (EN.Certificate.SharedKeys.v09847, maskMove75), (EN.Certificate.SharedKeys.v13081, maskMove76), (EN.Certificate.SharedKeys.v10395, maskMove95), (EN.Certificate.SharedKeys.v11192, maskMove87), (EN.Certificate.SharedKeys.v13589, maskMove77), (EN.Certificate.SharedKeys.v13962, maskMove78), (EN.Certificate.SharedKeys.v10291, maskMove92), (EN.Certificate.SharedKeys.v13489, maskMove88), (EN.Certificate.SharedKeys.v11101, maskMove79), (EN.Certificate.SharedKeys.v13913, maskMove80), (EN.Certificate.SharedKeys.v14673, maskMove93), (EN.Certificate.SharedKeys.v14854, maskMove89), (EN.Certificate.SharedKeys.v14811, maskMove81), (EN.Certificate.SharedKeys.v15092, maskMove82)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (2226547) 67108864, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05601, maskMove0), (EN.Certificate.SharedKeys.v16362, maskMove49), (EN.Certificate.SharedKeys.v17151, maskMove50), (EN.Certificate.SharedKeys.v17176, maskMove51), (EN.Certificate.SharedKeys.v18765, maskMove52), (EN.Certificate.SharedKeys.v18266, maskMove53), (EN.Certificate.SharedKeys.v19173, maskMove54), (EN.Certificate.SharedKeys.v22376, maskMove55), (EN.Certificate.SharedKeys.v23043, maskMove56), (EN.Certificate.SharedKeys.v18305, maskMove2), (EN.Certificate.SharedKeys.v22408, maskMove4), (EN.Certificate.SharedKeys.v19263, maskMove6), (EN.Certificate.SharedKeys.v23090, maskMove8), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v26249, maskMove12), (EN.Certificate.SharedKeys.v26343, maskMove14), (EN.Certificate.SharedKeys.v27157, maskMove16), (EN.Certificate.SharedKeys.v24585, maskMove34), (EN.Certificate.SharedKeys.v24967, maskMove36), (EN.Certificate.SharedKeys.v25000, maskMove38), (EN.Certificate.SharedKeys.v27358, maskMove40), (EN.Certificate.SharedKeys.v27590, maskMove42), (EN.Certificate.SharedKeys.v27908, maskMove44), (EN.Certificate.SharedKeys.v28623, maskMove46), (EN.Certificate.SharedKeys.v29308, maskMove48), (EN.Certificate.SharedKeys.v27659, maskMove18), (EN.Certificate.SharedKeys.v28736, maskMove20), (EN.Certificate.SharedKeys.v27992, maskMove22), (EN.Certificate.SharedKeys.v29443, maskMove24), (EN.Certificate.SharedKeys.v29789, maskMove26), (EN.Certificate.SharedKeys.v29974, maskMove28), (EN.Certificate.SharedKeys.v30048, maskMove30), (EN.Certificate.SharedKeys.v30223, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (896867) 67108864, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05600, maskMove0), (EN.Certificate.SharedKeys.v16921, maskMove97), (EN.Certificate.SharedKeys.v17151, maskMove50), (EN.Certificate.SharedKeys.v18652, maskMove60), (EN.Certificate.SharedKeys.v18765, maskMove52), (EN.Certificate.SharedKeys.v19001, maskMove61), (EN.Certificate.SharedKeys.v19173, maskMove54), (EN.Certificate.SharedKeys.v22933, maskMove62), (EN.Certificate.SharedKeys.v23043, maskMove56), (EN.Certificate.SharedKeys.v22238, maskMove3), (EN.Certificate.SharedKeys.v22408, maskMove4), (EN.Certificate.SharedKeys.v22968, maskMove7), (EN.Certificate.SharedKeys.v23090, maskMove8), (EN.Certificate.SharedKeys.v26128, maskMove11), (EN.Certificate.SharedKeys.v26249, maskMove12), (EN.Certificate.SharedKeys.v27079, maskMove15), (EN.Certificate.SharedKeys.v27157, maskMove16), (EN.Certificate.SharedKeys.v24878, maskMove98), (EN.Certificate.SharedKeys.v24967, maskMove36), (EN.Certificate.SharedKeys.v27319, maskMove39), (EN.Certificate.SharedKeys.v27358, maskMove40), (EN.Certificate.SharedKeys.v27800, maskMove99), (EN.Certificate.SharedKeys.v27908, maskMove44), (EN.Certificate.SharedKeys.v29230, maskMove47), (EN.Certificate.SharedKeys.v29308, maskMove48), (EN.Certificate.SharedKeys.v28670, maskMove19), (EN.Certificate.SharedKeys.v28736, maskMove20), (EN.Certificate.SharedKeys.v29365, maskMove23), (EN.Certificate.SharedKeys.v29443, maskMove24), (EN.Certificate.SharedKeys.v29928, maskMove27), (EN.Certificate.SharedKeys.v29974, maskMove28), (EN.Certificate.SharedKeys.v30132, maskMove31), (EN.Certificate.SharedKeys.v30223, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (2346037) 67108864, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05599, maskMove0), (EN.Certificate.SharedKeys.v16944, maskMove63), (EN.Certificate.SharedKeys.v17176, maskMove51), (EN.Certificate.SharedKeys.v18652, maskMove60), (EN.Certificate.SharedKeys.v18765, maskMove52), (EN.Certificate.SharedKeys.v22200, maskMove64), (EN.Certificate.SharedKeys.v22376, maskMove55), (EN.Certificate.SharedKeys.v22933, maskMove62), (EN.Certificate.SharedKeys.v23043, maskMove56), (EN.Certificate.SharedKeys.v19102, maskMove5), (EN.Certificate.SharedKeys.v19263, maskMove6), (EN.Certificate.SharedKeys.v22968, maskMove7), (EN.Certificate.SharedKeys.v23090, maskMove8), (EN.Certificate.SharedKeys.v26287, maskMove13), (EN.Certificate.SharedKeys.v26343, maskMove14), (EN.Certificate.SharedKeys.v27079, maskMove15), (EN.Certificate.SharedKeys.v27157, maskMove16), (EN.Certificate.SharedKeys.v24905, maskMove37), (EN.Certificate.SharedKeys.v25000, maskMove38), (EN.Certificate.SharedKeys.v27319, maskMove39), (EN.Certificate.SharedKeys.v27358, maskMove40), (EN.Certificate.SharedKeys.v28557, maskMove45), (EN.Certificate.SharedKeys.v28623, maskMove46), (EN.Certificate.SharedKeys.v29230, maskMove47), (EN.Certificate.SharedKeys.v29308, maskMove48), (EN.Certificate.SharedKeys.v27939, maskMove21), (EN.Certificate.SharedKeys.v27992, maskMove22), (EN.Certificate.SharedKeys.v29365, maskMove23), (EN.Certificate.SharedKeys.v29443, maskMove24), (EN.Certificate.SharedKeys.v30005, maskMove29), (EN.Certificate.SharedKeys.v30048, maskMove30), (EN.Certificate.SharedKeys.v30132, maskMove31), (EN.Certificate.SharedKeys.v30223, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05936
end
