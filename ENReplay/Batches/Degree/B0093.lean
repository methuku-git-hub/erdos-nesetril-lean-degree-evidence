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
namespace EN.Certificate.ReplayDegreeRows.Rows05952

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
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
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
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3553431) 67108864, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05598, maskMove0), (EN.Certificate.SharedKeys.v18038, maskMove1), (EN.Certificate.SharedKeys.v18266, maskMove2), (EN.Certificate.SharedKeys.v19001, maskMove3), (EN.Certificate.SharedKeys.v19173, maskMove4), (EN.Certificate.SharedKeys.v22200, maskMove5), (EN.Certificate.SharedKeys.v22376, maskMove6), (EN.Certificate.SharedKeys.v22933, maskMove7), (EN.Certificate.SharedKeys.v23043, maskMove8), (EN.Certificate.SharedKeys.v25654, maskMove9), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v26128, maskMove11), (EN.Certificate.SharedKeys.v26249, maskMove12), (EN.Certificate.SharedKeys.v26287, maskMove13), (EN.Certificate.SharedKeys.v26343, maskMove14), (EN.Certificate.SharedKeys.v27079, maskMove15), (EN.Certificate.SharedKeys.v27157, maskMove16), (EN.Certificate.SharedKeys.v27490, maskMove17), (EN.Certificate.SharedKeys.v27590, maskMove18), (EN.Certificate.SharedKeys.v27800, maskMove19), (EN.Certificate.SharedKeys.v27908, maskMove20), (EN.Certificate.SharedKeys.v28557, maskMove21), (EN.Certificate.SharedKeys.v28623, maskMove22), (EN.Certificate.SharedKeys.v29230, maskMove23), (EN.Certificate.SharedKeys.v29308, maskMove24), (EN.Certificate.SharedKeys.v29723, maskMove25), (EN.Certificate.SharedKeys.v29789, maskMove26), (EN.Certificate.SharedKeys.v29928, maskMove27), (EN.Certificate.SharedKeys.v29974, maskMove28), (EN.Certificate.SharedKeys.v30005, maskMove29), (EN.Certificate.SharedKeys.v30048, maskMove30), (EN.Certificate.SharedKeys.v30132, maskMove31), (EN.Certificate.SharedKeys.v30223, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5464175) 67108864, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05597, maskMove0), (EN.Certificate.SharedKeys.v18089, maskMove33), (EN.Certificate.SharedKeys.v18305, maskMove34), (EN.Certificate.SharedKeys.v22238, maskMove35), (EN.Certificate.SharedKeys.v22408, maskMove36), (EN.Certificate.SharedKeys.v19102, maskMove37), (EN.Certificate.SharedKeys.v19263, maskMove38), (EN.Certificate.SharedKeys.v22968, maskMove39), (EN.Certificate.SharedKeys.v23090, maskMove40), (EN.Certificate.SharedKeys.v25654, maskMove9), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v26128, maskMove11), (EN.Certificate.SharedKeys.v26249, maskMove12), (EN.Certificate.SharedKeys.v26287, maskMove13), (EN.Certificate.SharedKeys.v26343, maskMove14), (EN.Certificate.SharedKeys.v27079, maskMove15), (EN.Certificate.SharedKeys.v27157, maskMove16), (EN.Certificate.SharedKeys.v27614, maskMove41), (EN.Certificate.SharedKeys.v27659, maskMove42), (EN.Certificate.SharedKeys.v28670, maskMove43), (EN.Certificate.SharedKeys.v28736, maskMove44), (EN.Certificate.SharedKeys.v27939, maskMove45), (EN.Certificate.SharedKeys.v27992, maskMove46), (EN.Certificate.SharedKeys.v29365, maskMove47), (EN.Certificate.SharedKeys.v29443, maskMove48), (EN.Certificate.SharedKeys.v29723, maskMove25), (EN.Certificate.SharedKeys.v29789, maskMove26), (EN.Certificate.SharedKeys.v29928, maskMove27), (EN.Certificate.SharedKeys.v29974, maskMove28), (EN.Certificate.SharedKeys.v30005, maskMove29), (EN.Certificate.SharedKeys.v30048, maskMove30), (EN.Certificate.SharedKeys.v30132, maskMove31), (EN.Certificate.SharedKeys.v30223, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-808955) 33554432, #[(⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05596, maskMove0), (EN.Certificate.SharedKeys.v24502, maskMove49), (EN.Certificate.SharedKeys.v24585, maskMove50), (EN.Certificate.SharedKeys.v24878, maskMove51), (EN.Certificate.SharedKeys.v24967, maskMove52), (EN.Certificate.SharedKeys.v24905, maskMove53), (EN.Certificate.SharedKeys.v25000, maskMove54), (EN.Certificate.SharedKeys.v27319, maskMove55), (EN.Certificate.SharedKeys.v27358, maskMove56), (EN.Certificate.SharedKeys.v27490, maskMove17), (EN.Certificate.SharedKeys.v27590, maskMove18), (EN.Certificate.SharedKeys.v27800, maskMove19), (EN.Certificate.SharedKeys.v27908, maskMove20), (EN.Certificate.SharedKeys.v28557, maskMove21), (EN.Certificate.SharedKeys.v28623, maskMove22), (EN.Certificate.SharedKeys.v29230, maskMove23), (EN.Certificate.SharedKeys.v29308, maskMove24), (EN.Certificate.SharedKeys.v27614, maskMove41), (EN.Certificate.SharedKeys.v27659, maskMove42), (EN.Certificate.SharedKeys.v28670, maskMove43), (EN.Certificate.SharedKeys.v28736, maskMove44), (EN.Certificate.SharedKeys.v27939, maskMove45), (EN.Certificate.SharedKeys.v27992, maskMove46), (EN.Certificate.SharedKeys.v29365, maskMove47), (EN.Certificate.SharedKeys.v29443, maskMove48), (EN.Certificate.SharedKeys.v29723, maskMove25), (EN.Certificate.SharedKeys.v29789, maskMove26), (EN.Certificate.SharedKeys.v29928, maskMove27), (EN.Certificate.SharedKeys.v29974, maskMove28), (EN.Certificate.SharedKeys.v30005, maskMove29), (EN.Certificate.SharedKeys.v30048, maskMove30), (EN.Certificate.SharedKeys.v30132, maskMove31), (EN.Certificate.SharedKeys.v30223, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (98175) 67108864, #[(⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02749, maskMove57), (EN.Certificate.SharedKeys.v05608, maskMove58), (EN.Certificate.SharedKeys.v07695, maskMove59), (EN.Certificate.SharedKeys.v09705, maskMove60), (EN.Certificate.SharedKeys.v10605, maskMove61), (EN.Certificate.SharedKeys.v07780, maskMove62), (EN.Certificate.SharedKeys.v10606, maskMove63), (EN.Certificate.SharedKeys.v12946, maskMove64), (EN.Certificate.SharedKeys.v13780, maskMove65), (EN.Certificate.SharedKeys.v09833, maskMove66), (EN.Certificate.SharedKeys.v13093, maskMove67), (EN.Certificate.SharedKeys.v13556, maskMove68), (EN.Certificate.SharedKeys.v13930, maskMove69), (EN.Certificate.SharedKeys.v11114, maskMove70), (EN.Certificate.SharedKeys.v13932, maskMove71), (EN.Certificate.SharedKeys.v14825, maskMove72), (EN.Certificate.SharedKeys.v15112, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (347975) 67108864, #[(⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02750, maskMove57), (EN.Certificate.SharedKeys.v05607, maskMove0), (EN.Certificate.SharedKeys.v07695, maskMove59), (EN.Certificate.SharedKeys.v07778, maskMove74), (EN.Certificate.SharedKeys.v10605, maskMove61), (EN.Certificate.SharedKeys.v09703, maskMove75), (EN.Certificate.SharedKeys.v10606, maskMove63), (EN.Certificate.SharedKeys.v12945, maskMove76), (EN.Certificate.SharedKeys.v13780, maskMove65), (EN.Certificate.SharedKeys.v09830, maskMove77), (EN.Certificate.SharedKeys.v13093, maskMove67), (EN.Certificate.SharedKeys.v11111, maskMove78), (EN.Certificate.SharedKeys.v13930, maskMove69), (EN.Certificate.SharedKeys.v13558, maskMove79), (EN.Certificate.SharedKeys.v13932, maskMove71), (EN.Certificate.SharedKeys.v14822, maskMove80), (EN.Certificate.SharedKeys.v15112, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (197563) 8388608, #[(⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02747, maskMove57), (EN.Certificate.SharedKeys.v06380, maskMove81), (EN.Certificate.SharedKeys.v09703, maskMove75), (EN.Certificate.SharedKeys.v07780, maskMove62), (EN.Certificate.SharedKeys.v10606, maskMove63), (EN.Certificate.SharedKeys.v12577, maskMove82), (EN.Certificate.SharedKeys.v12945, maskMove76), (EN.Certificate.SharedKeys.v12946, maskMove64), (EN.Certificate.SharedKeys.v13780, maskMove65), (EN.Certificate.SharedKeys.v10363, maskMove83), (EN.Certificate.SharedKeys.v13558, maskMove79), (EN.Certificate.SharedKeys.v11114, maskMove70), (EN.Certificate.SharedKeys.v13932, maskMove71), (EN.Certificate.SharedKeys.v14656, maskMove84), (EN.Certificate.SharedKeys.v14822, maskMove80), (EN.Certificate.SharedKeys.v14825, maskMove72), (EN.Certificate.SharedKeys.v15112, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2279349) 67108864, #[(⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02748, maskMove57), (EN.Certificate.SharedKeys.v06379, maskMove85), (EN.Certificate.SharedKeys.v07778, maskMove74), (EN.Certificate.SharedKeys.v09705, maskMove60), (EN.Certificate.SharedKeys.v10605, maskMove61), (EN.Certificate.SharedKeys.v12577, maskMove82), (EN.Certificate.SharedKeys.v12945, maskMove76), (EN.Certificate.SharedKeys.v12946, maskMove64), (EN.Certificate.SharedKeys.v13780, maskMove65), (EN.Certificate.SharedKeys.v10362, maskMove86), (EN.Certificate.SharedKeys.v11111, maskMove78), (EN.Certificate.SharedKeys.v13556, maskMove68), (EN.Certificate.SharedKeys.v13930, maskMove69), (EN.Certificate.SharedKeys.v14656, maskMove84), (EN.Certificate.SharedKeys.v14822, maskMove80), (EN.Certificate.SharedKeys.v14825, maskMove72), (EN.Certificate.SharedKeys.v15112, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-549193) 33554432, #[(⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02746, maskMove57), (EN.Certificate.SharedKeys.v08237, maskMove87), (EN.Certificate.SharedKeys.v09830, maskMove77), (EN.Certificate.SharedKeys.v09833, maskMove66), (EN.Certificate.SharedKeys.v13093, maskMove67), (EN.Certificate.SharedKeys.v10362, maskMove86), (EN.Certificate.SharedKeys.v11111, maskMove78), (EN.Certificate.SharedKeys.v13556, maskMove68), (EN.Certificate.SharedKeys.v13930, maskMove69), (EN.Certificate.SharedKeys.v10363, maskMove83), (EN.Certificate.SharedKeys.v13558, maskMove79), (EN.Certificate.SharedKeys.v11114, maskMove70), (EN.Certificate.SharedKeys.v13932, maskMove71), (EN.Certificate.SharedKeys.v14656, maskMove84), (EN.Certificate.SharedKeys.v14822, maskMove80), (EN.Certificate.SharedKeys.v14825, maskMove72), (EN.Certificate.SharedKeys.v15112, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (110051) 16777216, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05608, maskMove0), (EN.Certificate.SharedKeys.v16363, maskMove88), (EN.Certificate.SharedKeys.v17152, maskMove89), (EN.Certificate.SharedKeys.v17178, maskMove90), (EN.Certificate.SharedKeys.v18767, maskMove91), (EN.Certificate.SharedKeys.v18267, maskMove2), (EN.Certificate.SharedKeys.v19174, maskMove4), (EN.Certificate.SharedKeys.v22377, maskMove6), (EN.Certificate.SharedKeys.v23044, maskMove8), (EN.Certificate.SharedKeys.v18303, maskMove34), (EN.Certificate.SharedKeys.v22410, maskMove36), (EN.Certificate.SharedKeys.v19265, maskMove38), (EN.Certificate.SharedKeys.v23093, maskMove40), (EN.Certificate.SharedKeys.v25710, maskMove10), (EN.Certificate.SharedKeys.v26250, maskMove12), (EN.Certificate.SharedKeys.v26345, maskMove14), (EN.Certificate.SharedKeys.v27158, maskMove16), (EN.Certificate.SharedKeys.v24586, maskMove50), (EN.Certificate.SharedKeys.v24968, maskMove52), (EN.Certificate.SharedKeys.v25003, maskMove54), (EN.Certificate.SharedKeys.v27359, maskMove56), (EN.Certificate.SharedKeys.v27591, maskMove18), (EN.Certificate.SharedKeys.v27909, maskMove20), (EN.Certificate.SharedKeys.v28624, maskMove22), (EN.Certificate.SharedKeys.v29309, maskMove24), (EN.Certificate.SharedKeys.v27661, maskMove42), (EN.Certificate.SharedKeys.v28738, maskMove44), (EN.Certificate.SharedKeys.v27994, maskMove46), (EN.Certificate.SharedKeys.v29445, maskMove48), (EN.Certificate.SharedKeys.v29790, maskMove26), (EN.Certificate.SharedKeys.v29975, maskMove28), (EN.Certificate.SharedKeys.v30050, maskMove30), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1010869) 67108864, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05607, maskMove0), (EN.Certificate.SharedKeys.v16926, maskMove92), (EN.Certificate.SharedKeys.v17152, maskMove89), (EN.Certificate.SharedKeys.v18654, maskMove93), (EN.Certificate.SharedKeys.v18767, maskMove91), (EN.Certificate.SharedKeys.v19002, maskMove3), (EN.Certificate.SharedKeys.v19174, maskMove4), (EN.Certificate.SharedKeys.v22934, maskMove7), (EN.Certificate.SharedKeys.v23044, maskMove8), (EN.Certificate.SharedKeys.v22240, maskMove35), (EN.Certificate.SharedKeys.v22410, maskMove36), (EN.Certificate.SharedKeys.v22972, maskMove39), (EN.Certificate.SharedKeys.v23093, maskMove40), (EN.Certificate.SharedKeys.v26129, maskMove11), (EN.Certificate.SharedKeys.v26250, maskMove12), (EN.Certificate.SharedKeys.v27080, maskMove15), (EN.Certificate.SharedKeys.v27158, maskMove16), (EN.Certificate.SharedKeys.v24882, maskMove94), (EN.Certificate.SharedKeys.v24968, maskMove52), (EN.Certificate.SharedKeys.v27320, maskMove55), (EN.Certificate.SharedKeys.v27359, maskMove56), (EN.Certificate.SharedKeys.v27805, maskMove95), (EN.Certificate.SharedKeys.v27909, maskMove20), (EN.Certificate.SharedKeys.v29231, maskMove23), (EN.Certificate.SharedKeys.v29309, maskMove24), (EN.Certificate.SharedKeys.v28672, maskMove43), (EN.Certificate.SharedKeys.v28738, maskMove44), (EN.Certificate.SharedKeys.v29367, maskMove47), (EN.Certificate.SharedKeys.v29445, maskMove48), (EN.Certificate.SharedKeys.v29929, maskMove27), (EN.Certificate.SharedKeys.v29975, maskMove28), (EN.Certificate.SharedKeys.v30133, maskMove31), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (284295) 33554432, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05606, maskMove0), (EN.Certificate.SharedKeys.v16947, maskMove96), (EN.Certificate.SharedKeys.v17178, maskMove90), (EN.Certificate.SharedKeys.v18654, maskMove93), (EN.Certificate.SharedKeys.v18767, maskMove91), (EN.Certificate.SharedKeys.v22201, maskMove5), (EN.Certificate.SharedKeys.v22377, maskMove6), (EN.Certificate.SharedKeys.v22934, maskMove7), (EN.Certificate.SharedKeys.v23044, maskMove8), (EN.Certificate.SharedKeys.v19105, maskMove37), (EN.Certificate.SharedKeys.v19265, maskMove38), (EN.Certificate.SharedKeys.v22972, maskMove39), (EN.Certificate.SharedKeys.v23093, maskMove40), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26345, maskMove14), (EN.Certificate.SharedKeys.v27080, maskMove15), (EN.Certificate.SharedKeys.v27158, maskMove16), (EN.Certificate.SharedKeys.v24908, maskMove53), (EN.Certificate.SharedKeys.v25003, maskMove54), (EN.Certificate.SharedKeys.v27320, maskMove55), (EN.Certificate.SharedKeys.v27359, maskMove56), (EN.Certificate.SharedKeys.v28558, maskMove21), (EN.Certificate.SharedKeys.v28624, maskMove22), (EN.Certificate.SharedKeys.v29231, maskMove23), (EN.Certificate.SharedKeys.v29309, maskMove24), (EN.Certificate.SharedKeys.v27943, maskMove45), (EN.Certificate.SharedKeys.v27994, maskMove46), (EN.Certificate.SharedKeys.v29367, maskMove47), (EN.Certificate.SharedKeys.v29445, maskMove48), (EN.Certificate.SharedKeys.v30007, maskMove29), (EN.Certificate.SharedKeys.v30050, maskMove30), (EN.Certificate.SharedKeys.v30133, maskMove31), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (43335) 8388608, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05605, maskMove0), (EN.Certificate.SharedKeys.v18039, maskMove1), (EN.Certificate.SharedKeys.v18267, maskMove2), (EN.Certificate.SharedKeys.v19002, maskMove3), (EN.Certificate.SharedKeys.v19174, maskMove4), (EN.Certificate.SharedKeys.v22201, maskMove5), (EN.Certificate.SharedKeys.v22377, maskMove6), (EN.Certificate.SharedKeys.v22934, maskMove7), (EN.Certificate.SharedKeys.v23044, maskMove8), (EN.Certificate.SharedKeys.v25652, maskMove9), (EN.Certificate.SharedKeys.v25710, maskMove10), (EN.Certificate.SharedKeys.v26129, maskMove11), (EN.Certificate.SharedKeys.v26250, maskMove12), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26345, maskMove14), (EN.Certificate.SharedKeys.v27080, maskMove15), (EN.Certificate.SharedKeys.v27158, maskMove16), (EN.Certificate.SharedKeys.v27491, maskMove17), (EN.Certificate.SharedKeys.v27591, maskMove18), (EN.Certificate.SharedKeys.v27805, maskMove95), (EN.Certificate.SharedKeys.v27909, maskMove20), (EN.Certificate.SharedKeys.v28558, maskMove21), (EN.Certificate.SharedKeys.v28624, maskMove22), (EN.Certificate.SharedKeys.v29231, maskMove23), (EN.Certificate.SharedKeys.v29309, maskMove24), (EN.Certificate.SharedKeys.v29724, maskMove25), (EN.Certificate.SharedKeys.v29790, maskMove26), (EN.Certificate.SharedKeys.v29929, maskMove27), (EN.Certificate.SharedKeys.v29975, maskMove28), (EN.Certificate.SharedKeys.v30007, maskMove29), (EN.Certificate.SharedKeys.v30050, maskMove30), (EN.Certificate.SharedKeys.v30133, maskMove31), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2285897) 67108864, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05604, maskMove0), (EN.Certificate.SharedKeys.v18087, maskMove33), (EN.Certificate.SharedKeys.v18303, maskMove34), (EN.Certificate.SharedKeys.v22240, maskMove35), (EN.Certificate.SharedKeys.v22410, maskMove36), (EN.Certificate.SharedKeys.v19105, maskMove37), (EN.Certificate.SharedKeys.v19265, maskMove38), (EN.Certificate.SharedKeys.v22972, maskMove39), (EN.Certificate.SharedKeys.v23093, maskMove40), (EN.Certificate.SharedKeys.v25652, maskMove9), (EN.Certificate.SharedKeys.v25710, maskMove10), (EN.Certificate.SharedKeys.v26129, maskMove11), (EN.Certificate.SharedKeys.v26250, maskMove12), (EN.Certificate.SharedKeys.v26291, maskMove13), (EN.Certificate.SharedKeys.v26345, maskMove14), (EN.Certificate.SharedKeys.v27080, maskMove15), (EN.Certificate.SharedKeys.v27158, maskMove16), (EN.Certificate.SharedKeys.v27618, maskMove41), (EN.Certificate.SharedKeys.v27661, maskMove42), (EN.Certificate.SharedKeys.v28672, maskMove43), (EN.Certificate.SharedKeys.v28738, maskMove44), (EN.Certificate.SharedKeys.v27943, maskMove45), (EN.Certificate.SharedKeys.v27994, maskMove46), (EN.Certificate.SharedKeys.v29367, maskMove47), (EN.Certificate.SharedKeys.v29445, maskMove48), (EN.Certificate.SharedKeys.v29724, maskMove25), (EN.Certificate.SharedKeys.v29790, maskMove26), (EN.Certificate.SharedKeys.v29929, maskMove27), (EN.Certificate.SharedKeys.v29975, maskMove28), (EN.Certificate.SharedKeys.v30007, maskMove29), (EN.Certificate.SharedKeys.v30050, maskMove30), (EN.Certificate.SharedKeys.v30133, maskMove31), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1923979) 67108864, #[(⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05603, maskMove0), (EN.Certificate.SharedKeys.v24503, maskMove49), (EN.Certificate.SharedKeys.v24586, maskMove50), (EN.Certificate.SharedKeys.v24882, maskMove94), (EN.Certificate.SharedKeys.v24968, maskMove52), (EN.Certificate.SharedKeys.v24908, maskMove53), (EN.Certificate.SharedKeys.v25003, maskMove54), (EN.Certificate.SharedKeys.v27320, maskMove55), (EN.Certificate.SharedKeys.v27359, maskMove56), (EN.Certificate.SharedKeys.v27491, maskMove17), (EN.Certificate.SharedKeys.v27591, maskMove18), (EN.Certificate.SharedKeys.v27805, maskMove95), (EN.Certificate.SharedKeys.v27909, maskMove20), (EN.Certificate.SharedKeys.v28558, maskMove21), (EN.Certificate.SharedKeys.v28624, maskMove22), (EN.Certificate.SharedKeys.v29231, maskMove23), (EN.Certificate.SharedKeys.v29309, maskMove24), (EN.Certificate.SharedKeys.v27618, maskMove41), (EN.Certificate.SharedKeys.v27661, maskMove42), (EN.Certificate.SharedKeys.v28672, maskMove43), (EN.Certificate.SharedKeys.v28738, maskMove44), (EN.Certificate.SharedKeys.v27943, maskMove45), (EN.Certificate.SharedKeys.v27994, maskMove46), (EN.Certificate.SharedKeys.v29367, maskMove47), (EN.Certificate.SharedKeys.v29445, maskMove48), (EN.Certificate.SharedKeys.v29724, maskMove25), (EN.Certificate.SharedKeys.v29790, maskMove26), (EN.Certificate.SharedKeys.v29929, maskMove27), (EN.Certificate.SharedKeys.v29975, maskMove28), (EN.Certificate.SharedKeys.v30007, maskMove29), (EN.Certificate.SharedKeys.v30050, maskMove30), (EN.Certificate.SharedKeys.v30133, maskMove31), (EN.Certificate.SharedKeys.v30224, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2834187) 67108864, #[(⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02771, maskMove57), (EN.Certificate.SharedKeys.v05615, maskMove0), (EN.Certificate.SharedKeys.v07706, maskMove59), (EN.Certificate.SharedKeys.v07774, maskMove74), (EN.Certificate.SharedKeys.v10620, maskMove61), (EN.Certificate.SharedKeys.v09684, maskMove75), (EN.Certificate.SharedKeys.v10703, maskMove63), (EN.Certificate.SharedKeys.v12953, maskMove76), (EN.Certificate.SharedKeys.v13801, maskMove65), (EN.Certificate.SharedKeys.v09854, maskMove77), (EN.Certificate.SharedKeys.v13088, maskMove67), (EN.Certificate.SharedKeys.v11107, maskMove78), (EN.Certificate.SharedKeys.v13919, maskMove69), (EN.Certificate.SharedKeys.v13582, maskMove97), (EN.Certificate.SharedKeys.v14022, maskMove71), (EN.Certificate.SharedKeys.v14818, maskMove80), (EN.Certificate.SharedKeys.v15119, maskMove73)]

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
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-5080679) 67108864, #[(⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02770, maskMove57), (EN.Certificate.SharedKeys.v05677, maskMove58), (EN.Certificate.SharedKeys.v07706, maskMove59), (EN.Certificate.SharedKeys.v09729, maskMove60), (EN.Certificate.SharedKeys.v10620, maskMove61), (EN.Certificate.SharedKeys.v07858, maskMove62), (EN.Certificate.SharedKeys.v10703, maskMove63), (EN.Certificate.SharedKeys.v12996, maskMove64), (EN.Certificate.SharedKeys.v13801, maskMove65), (EN.Certificate.SharedKeys.v10005, maskMove66), (EN.Certificate.SharedKeys.v13088, maskMove67), (EN.Certificate.SharedKeys.v13544, maskMove68), (EN.Certificate.SharedKeys.v13919, maskMove69), (EN.Certificate.SharedKeys.v11239, maskMove70), (EN.Certificate.SharedKeys.v14022, maskMove71), (EN.Certificate.SharedKeys.v14878, maskMove72), (EN.Certificate.SharedKeys.v15119, maskMove73)]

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

end EN.Certificate.ReplayDegreeRows.Rows05952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05968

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
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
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
  source := 10925
  destination := 5941
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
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
  source := 19117
  destination := 1916
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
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
  source := 27309
  destination := 7100
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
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
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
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
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 701
  destination := 701
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3453
  destination := 2941
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18813
  destination := 2942
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19837
  destination := 6909
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134525
  destination := 7095
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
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
  source := 150909
  destination := 39675
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526717
  destination := 6845
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527741
  destination := 39550
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543101
  destination := 7102
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544125
  destination := 39678
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658813
  destination := 43895
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674173
  destination := 43901
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675197
  destination := 44027
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1051005
  destination := 42109
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052029
  destination := 42235
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182077
  destination := 44343
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183101
  destination := 44407
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198461
  destination := 44475
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199485
  destination := 44539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1576317
  destination := 44477
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591677
  destination := 44413
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592701
  destination := 44541
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706365
  destination := 44859
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707389
  destination := 44923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722749
  destination := 44925
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723773
  destination := 44927
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19805
  destination := 6905
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134493
  destination := 7091
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150877
  destination := 39673
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527709
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544093
  destination := 39674
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658781
  destination := 43893
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675165
  destination := 44026
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051997
  destination := 42233
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068381
  destination := 44281
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199453
  destination := 44538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576285
  destination := 44476
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592669
  destination := 44540
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707357
  destination := 44922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723741
  destination := 44926
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067357
  destination := 42234
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198429
  destination := 44474
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591645
  destination := 44412
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722717
  destination := 44924
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182045
  destination := 44341
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706333
  destination := 44858
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575261
  destination := 44348
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050973
  destination := 42101
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067389
  destination := 42238
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1068413
  destination := 44283
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4313989) 67108864, #[(⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02769, maskMove0), (EN.Certificate.SharedKeys.v06282, maskMove1), (EN.Certificate.SharedKeys.v07774, maskMove2), (EN.Certificate.SharedKeys.v09729, maskMove3), (EN.Certificate.SharedKeys.v10620, maskMove4), (EN.Certificate.SharedKeys.v12542, maskMove5), (EN.Certificate.SharedKeys.v12953, maskMove6), (EN.Certificate.SharedKeys.v12996, maskMove7), (EN.Certificate.SharedKeys.v13801, maskMove8), (EN.Certificate.SharedKeys.v10323, maskMove9), (EN.Certificate.SharedKeys.v11107, maskMove10), (EN.Certificate.SharedKeys.v13544, maskMove11), (EN.Certificate.SharedKeys.v13919, maskMove12), (EN.Certificate.SharedKeys.v14668, maskMove13), (EN.Certificate.SharedKeys.v14818, maskMove14), (EN.Certificate.SharedKeys.v14878, maskMove15), (EN.Certificate.SharedKeys.v15119, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1032773) 16777216, #[(⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02768, maskMove0), (EN.Certificate.SharedKeys.v06295, maskMove17), (EN.Certificate.SharedKeys.v09684, maskMove18), (EN.Certificate.SharedKeys.v07858, maskMove19), (EN.Certificate.SharedKeys.v10703, maskMove20), (EN.Certificate.SharedKeys.v12542, maskMove5), (EN.Certificate.SharedKeys.v12953, maskMove6), (EN.Certificate.SharedKeys.v12996, maskMove7), (EN.Certificate.SharedKeys.v13801, maskMove8), (EN.Certificate.SharedKeys.v10329, maskMove21), (EN.Certificate.SharedKeys.v13582, maskMove22), (EN.Certificate.SharedKeys.v11239, maskMove23), (EN.Certificate.SharedKeys.v14022, maskMove24), (EN.Certificate.SharedKeys.v14668, maskMove13), (EN.Certificate.SharedKeys.v14818, maskMove14), (EN.Certificate.SharedKeys.v14878, maskMove15), (EN.Certificate.SharedKeys.v15119, maskMove16)]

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
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-8475251) 67108864, #[(⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02767, maskMove0), (EN.Certificate.SharedKeys.v08272, maskMove25), (EN.Certificate.SharedKeys.v09854, maskMove26), (EN.Certificate.SharedKeys.v10005, maskMove27), (EN.Certificate.SharedKeys.v13088, maskMove28), (EN.Certificate.SharedKeys.v10323, maskMove9), (EN.Certificate.SharedKeys.v11107, maskMove10), (EN.Certificate.SharedKeys.v13544, maskMove11), (EN.Certificate.SharedKeys.v13919, maskMove12), (EN.Certificate.SharedKeys.v10329, maskMove21), (EN.Certificate.SharedKeys.v13582, maskMove22), (EN.Certificate.SharedKeys.v11239, maskMove23), (EN.Certificate.SharedKeys.v14022, maskMove24), (EN.Certificate.SharedKeys.v14668, maskMove13), (EN.Certificate.SharedKeys.v14818, maskMove14), (EN.Certificate.SharedKeys.v14878, maskMove15), (EN.Certificate.SharedKeys.v15119, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-653477) 33554432, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05615, maskMove29), (EN.Certificate.SharedKeys.v16364, maskMove30), (EN.Certificate.SharedKeys.v17154, maskMove31), (EN.Certificate.SharedKeys.v17177, maskMove32), (EN.Certificate.SharedKeys.v18769, maskMove33), (EN.Certificate.SharedKeys.v18264, maskMove34), (EN.Certificate.SharedKeys.v19176, maskMove35), (EN.Certificate.SharedKeys.v22378, maskMove36), (EN.Certificate.SharedKeys.v23047, maskMove37), (EN.Certificate.SharedKeys.v18306, maskMove38), (EN.Certificate.SharedKeys.v22409, maskMove39), (EN.Certificate.SharedKeys.v19264, maskMove40), (EN.Certificate.SharedKeys.v23091, maskMove41), (EN.Certificate.SharedKeys.v25709, maskMove42), (EN.Certificate.SharedKeys.v26253, maskMove43), (EN.Certificate.SharedKeys.v26344, maskMove44), (EN.Certificate.SharedKeys.v27159, maskMove45), (EN.Certificate.SharedKeys.v24587, maskMove46), (EN.Certificate.SharedKeys.v24970, maskMove47), (EN.Certificate.SharedKeys.v25001, maskMove48), (EN.Certificate.SharedKeys.v27360, maskMove49), (EN.Certificate.SharedKeys.v27594, maskMove50), (EN.Certificate.SharedKeys.v27912, maskMove51), (EN.Certificate.SharedKeys.v28625, maskMove52), (EN.Certificate.SharedKeys.v29310, maskMove53), (EN.Certificate.SharedKeys.v27660, maskMove54), (EN.Certificate.SharedKeys.v28737, maskMove55), (EN.Certificate.SharedKeys.v27993, maskMove56), (EN.Certificate.SharedKeys.v29444, maskMove57), (EN.Certificate.SharedKeys.v29791, maskMove58), (EN.Certificate.SharedKeys.v29976, maskMove59), (EN.Certificate.SharedKeys.v30049, maskMove60), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1755743) 67108864, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05614, maskMove29), (EN.Certificate.SharedKeys.v16928, maskMove62), (EN.Certificate.SharedKeys.v17154, maskMove31), (EN.Certificate.SharedKeys.v18656, maskMove63), (EN.Certificate.SharedKeys.v18769, maskMove33), (EN.Certificate.SharedKeys.v19003, maskMove64), (EN.Certificate.SharedKeys.v19176, maskMove35), (EN.Certificate.SharedKeys.v22936, maskMove65), (EN.Certificate.SharedKeys.v23047, maskMove37), (EN.Certificate.SharedKeys.v22239, maskMove66), (EN.Certificate.SharedKeys.v22409, maskMove39), (EN.Certificate.SharedKeys.v22970, maskMove67), (EN.Certificate.SharedKeys.v23091, maskMove41), (EN.Certificate.SharedKeys.v26132, maskMove68), (EN.Certificate.SharedKeys.v26253, maskMove43), (EN.Certificate.SharedKeys.v27081, maskMove69), (EN.Certificate.SharedKeys.v27159, maskMove45), (EN.Certificate.SharedKeys.v24883, maskMove70), (EN.Certificate.SharedKeys.v24970, maskMove47), (EN.Certificate.SharedKeys.v27322, maskMove71), (EN.Certificate.SharedKeys.v27360, maskMove49), (EN.Certificate.SharedKeys.v27808, maskMove72), (EN.Certificate.SharedKeys.v27912, maskMove51), (EN.Certificate.SharedKeys.v29232, maskMove73), (EN.Certificate.SharedKeys.v29310, maskMove53), (EN.Certificate.SharedKeys.v28671, maskMove74), (EN.Certificate.SharedKeys.v28737, maskMove55), (EN.Certificate.SharedKeys.v29366, maskMove75), (EN.Certificate.SharedKeys.v29444, maskMove57), (EN.Certificate.SharedKeys.v29930, maskMove76), (EN.Certificate.SharedKeys.v29976, maskMove59), (EN.Certificate.SharedKeys.v30134, maskMove77), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3237775) 67108864, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05613, maskMove29), (EN.Certificate.SharedKeys.v16945, maskMove78), (EN.Certificate.SharedKeys.v17177, maskMove32), (EN.Certificate.SharedKeys.v18656, maskMove63), (EN.Certificate.SharedKeys.v18769, maskMove33), (EN.Certificate.SharedKeys.v22202, maskMove79), (EN.Certificate.SharedKeys.v22378, maskMove36), (EN.Certificate.SharedKeys.v22936, maskMove65), (EN.Certificate.SharedKeys.v23047, maskMove37), (EN.Certificate.SharedKeys.v19104, maskMove80), (EN.Certificate.SharedKeys.v19264, maskMove40), (EN.Certificate.SharedKeys.v22970, maskMove67), (EN.Certificate.SharedKeys.v23091, maskMove41), (EN.Certificate.SharedKeys.v26288, maskMove81), (EN.Certificate.SharedKeys.v26344, maskMove44), (EN.Certificate.SharedKeys.v27081, maskMove69), (EN.Certificate.SharedKeys.v27159, maskMove45), (EN.Certificate.SharedKeys.v24907, maskMove82), (EN.Certificate.SharedKeys.v25001, maskMove48), (EN.Certificate.SharedKeys.v27322, maskMove71), (EN.Certificate.SharedKeys.v27360, maskMove49), (EN.Certificate.SharedKeys.v28559, maskMove83), (EN.Certificate.SharedKeys.v28625, maskMove52), (EN.Certificate.SharedKeys.v29232, maskMove73), (EN.Certificate.SharedKeys.v29310, maskMove53), (EN.Certificate.SharedKeys.v27940, maskMove84), (EN.Certificate.SharedKeys.v27993, maskMove56), (EN.Certificate.SharedKeys.v29366, maskMove75), (EN.Certificate.SharedKeys.v29444, maskMove57), (EN.Certificate.SharedKeys.v30006, maskMove85), (EN.Certificate.SharedKeys.v30049, maskMove60), (EN.Certificate.SharedKeys.v30134, maskMove77), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (957621) 33554432, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05612, maskMove29), (EN.Certificate.SharedKeys.v18036, maskMove86), (EN.Certificate.SharedKeys.v18264, maskMove34), (EN.Certificate.SharedKeys.v19003, maskMove64), (EN.Certificate.SharedKeys.v19176, maskMove35), (EN.Certificate.SharedKeys.v22202, maskMove79), (EN.Certificate.SharedKeys.v22378, maskMove36), (EN.Certificate.SharedKeys.v22936, maskMove65), (EN.Certificate.SharedKeys.v23047, maskMove37), (EN.Certificate.SharedKeys.v25650, maskMove87), (EN.Certificate.SharedKeys.v25709, maskMove42), (EN.Certificate.SharedKeys.v26132, maskMove68), (EN.Certificate.SharedKeys.v26253, maskMove43), (EN.Certificate.SharedKeys.v26288, maskMove81), (EN.Certificate.SharedKeys.v26344, maskMove44), (EN.Certificate.SharedKeys.v27081, maskMove69), (EN.Certificate.SharedKeys.v27159, maskMove45), (EN.Certificate.SharedKeys.v27494, maskMove88), (EN.Certificate.SharedKeys.v27594, maskMove50), (EN.Certificate.SharedKeys.v27808, maskMove72), (EN.Certificate.SharedKeys.v27912, maskMove51), (EN.Certificate.SharedKeys.v28559, maskMove83), (EN.Certificate.SharedKeys.v28625, maskMove52), (EN.Certificate.SharedKeys.v29232, maskMove73), (EN.Certificate.SharedKeys.v29310, maskMove53), (EN.Certificate.SharedKeys.v29725, maskMove89), (EN.Certificate.SharedKeys.v29791, maskMove58), (EN.Certificate.SharedKeys.v29930, maskMove76), (EN.Certificate.SharedKeys.v29976, maskMove59), (EN.Certificate.SharedKeys.v30006, maskMove85), (EN.Certificate.SharedKeys.v30049, maskMove60), (EN.Certificate.SharedKeys.v30134, maskMove77), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2576523) 67108864, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05611, maskMove29), (EN.Certificate.SharedKeys.v18090, maskMove90), (EN.Certificate.SharedKeys.v18306, maskMove38), (EN.Certificate.SharedKeys.v22239, maskMove66), (EN.Certificate.SharedKeys.v22409, maskMove39), (EN.Certificate.SharedKeys.v19104, maskMove80), (EN.Certificate.SharedKeys.v19264, maskMove40), (EN.Certificate.SharedKeys.v22970, maskMove67), (EN.Certificate.SharedKeys.v23091, maskMove41), (EN.Certificate.SharedKeys.v25650, maskMove87), (EN.Certificate.SharedKeys.v25709, maskMove42), (EN.Certificate.SharedKeys.v26132, maskMove68), (EN.Certificate.SharedKeys.v26253, maskMove43), (EN.Certificate.SharedKeys.v26288, maskMove81), (EN.Certificate.SharedKeys.v26344, maskMove44), (EN.Certificate.SharedKeys.v27081, maskMove69), (EN.Certificate.SharedKeys.v27159, maskMove45), (EN.Certificate.SharedKeys.v27615, maskMove91), (EN.Certificate.SharedKeys.v27660, maskMove54), (EN.Certificate.SharedKeys.v28671, maskMove74), (EN.Certificate.SharedKeys.v28737, maskMove55), (EN.Certificate.SharedKeys.v27940, maskMove84), (EN.Certificate.SharedKeys.v27993, maskMove56), (EN.Certificate.SharedKeys.v29366, maskMove75), (EN.Certificate.SharedKeys.v29444, maskMove57), (EN.Certificate.SharedKeys.v29725, maskMove89), (EN.Certificate.SharedKeys.v29791, maskMove58), (EN.Certificate.SharedKeys.v29930, maskMove76), (EN.Certificate.SharedKeys.v29976, maskMove59), (EN.Certificate.SharedKeys.v30006, maskMove85), (EN.Certificate.SharedKeys.v30049, maskMove60), (EN.Certificate.SharedKeys.v30134, maskMove77), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-16345) 2097152, #[(⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05610, maskMove29), (EN.Certificate.SharedKeys.v24504, maskMove92), (EN.Certificate.SharedKeys.v24587, maskMove46), (EN.Certificate.SharedKeys.v24883, maskMove70), (EN.Certificate.SharedKeys.v24970, maskMove47), (EN.Certificate.SharedKeys.v24907, maskMove82), (EN.Certificate.SharedKeys.v25001, maskMove48), (EN.Certificate.SharedKeys.v27322, maskMove71), (EN.Certificate.SharedKeys.v27360, maskMove49), (EN.Certificate.SharedKeys.v27494, maskMove88), (EN.Certificate.SharedKeys.v27594, maskMove50), (EN.Certificate.SharedKeys.v27808, maskMove72), (EN.Certificate.SharedKeys.v27912, maskMove51), (EN.Certificate.SharedKeys.v28559, maskMove83), (EN.Certificate.SharedKeys.v28625, maskMove52), (EN.Certificate.SharedKeys.v29232, maskMove73), (EN.Certificate.SharedKeys.v29310, maskMove53), (EN.Certificate.SharedKeys.v27615, maskMove91), (EN.Certificate.SharedKeys.v27660, maskMove54), (EN.Certificate.SharedKeys.v28671, maskMove74), (EN.Certificate.SharedKeys.v28737, maskMove55), (EN.Certificate.SharedKeys.v27940, maskMove84), (EN.Certificate.SharedKeys.v27993, maskMove56), (EN.Certificate.SharedKeys.v29366, maskMove75), (EN.Certificate.SharedKeys.v29444, maskMove57), (EN.Certificate.SharedKeys.v29725, maskMove89), (EN.Certificate.SharedKeys.v29791, maskMove58), (EN.Certificate.SharedKeys.v29930, maskMove76), (EN.Certificate.SharedKeys.v29976, maskMove59), (EN.Certificate.SharedKeys.v30006, maskMove85), (EN.Certificate.SharedKeys.v30049, maskMove60), (EN.Certificate.SharedKeys.v30134, maskMove77), (EN.Certificate.SharedKeys.v30225, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (426541) 67108864, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05622, maskMove29), (EN.Certificate.SharedKeys.v16365, maskMove30), (EN.Certificate.SharedKeys.v17155, maskMove31), (EN.Certificate.SharedKeys.v17186, maskMove32), (EN.Certificate.SharedKeys.v18770, maskMove33), (EN.Certificate.SharedKeys.v18268, maskMove93), (EN.Certificate.SharedKeys.v19177, maskMove35), (EN.Certificate.SharedKeys.v22380, maskMove36), (EN.Certificate.SharedKeys.v23048, maskMove37), (EN.Certificate.SharedKeys.v18328, maskMove38), (EN.Certificate.SharedKeys.v22419, maskMove39), (EN.Certificate.SharedKeys.v19280, maskMove40), (EN.Certificate.SharedKeys.v23100, maskMove41), (EN.Certificate.SharedKeys.v25713, maskMove94), (EN.Certificate.SharedKeys.v26254, maskMove43), (EN.Certificate.SharedKeys.v26354, maskMove44), (EN.Certificate.SharedKeys.v27160, maskMove45), (EN.Certificate.SharedKeys.v24570, maskMove46), (EN.Certificate.SharedKeys.v24958, maskMove47), (EN.Certificate.SharedKeys.v24996, maskMove95), (EN.Certificate.SharedKeys.v27353, maskMove96), (EN.Certificate.SharedKeys.v27582, maskMove50), (EN.Certificate.SharedKeys.v27898, maskMove51), (EN.Certificate.SharedKeys.v28626, maskMove52), (EN.Certificate.SharedKeys.v29311, maskMove53), (EN.Certificate.SharedKeys.v27669, maskMove54), (EN.Certificate.SharedKeys.v28747, maskMove55), (EN.Certificate.SharedKeys.v28003, maskMove56), (EN.Certificate.SharedKeys.v29455, maskMove57), (EN.Certificate.SharedKeys.v29792, maskMove58), (EN.Certificate.SharedKeys.v29977, maskMove59), (EN.Certificate.SharedKeys.v30058, maskMove60), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (3112327) 67108864, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05621, maskMove29), (EN.Certificate.SharedKeys.v16929, maskMove62), (EN.Certificate.SharedKeys.v17155, maskMove31), (EN.Certificate.SharedKeys.v18657, maskMove63), (EN.Certificate.SharedKeys.v18770, maskMove33), (EN.Certificate.SharedKeys.v19004, maskMove64), (EN.Certificate.SharedKeys.v19177, maskMove35), (EN.Certificate.SharedKeys.v22937, maskMove65), (EN.Certificate.SharedKeys.v23048, maskMove37), (EN.Certificate.SharedKeys.v22250, maskMove66), (EN.Certificate.SharedKeys.v22419, maskMove39), (EN.Certificate.SharedKeys.v22982, maskMove67), (EN.Certificate.SharedKeys.v23100, maskMove41), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26254, maskMove43), (EN.Certificate.SharedKeys.v27082, maskMove69), (EN.Certificate.SharedKeys.v27160, maskMove45), (EN.Certificate.SharedKeys.v24873, maskMove70), (EN.Certificate.SharedKeys.v24958, maskMove47), (EN.Certificate.SharedKeys.v27309, maskMove71), (EN.Certificate.SharedKeys.v27353, maskMove96), (EN.Certificate.SharedKeys.v27797, maskMove72), (EN.Certificate.SharedKeys.v27898, maskMove51), (EN.Certificate.SharedKeys.v29233, maskMove73), (EN.Certificate.SharedKeys.v29311, maskMove53), (EN.Certificate.SharedKeys.v28681, maskMove74), (EN.Certificate.SharedKeys.v28747, maskMove55), (EN.Certificate.SharedKeys.v29377, maskMove75), (EN.Certificate.SharedKeys.v29455, maskMove57), (EN.Certificate.SharedKeys.v29931, maskMove76), (EN.Certificate.SharedKeys.v29977, maskMove59), (EN.Certificate.SharedKeys.v30135, maskMove77), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-344357) 16777216, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05620, maskMove29), (EN.Certificate.SharedKeys.v16954, maskMove78), (EN.Certificate.SharedKeys.v17186, maskMove32), (EN.Certificate.SharedKeys.v18657, maskMove63), (EN.Certificate.SharedKeys.v18770, maskMove33), (EN.Certificate.SharedKeys.v22205, maskMove79), (EN.Certificate.SharedKeys.v22380, maskMove36), (EN.Certificate.SharedKeys.v22937, maskMove65), (EN.Certificate.SharedKeys.v23048, maskMove37), (EN.Certificate.SharedKeys.v19122, maskMove80), (EN.Certificate.SharedKeys.v19280, maskMove40), (EN.Certificate.SharedKeys.v22982, maskMove67), (EN.Certificate.SharedKeys.v23100, maskMove41), (EN.Certificate.SharedKeys.v26298, maskMove81), (EN.Certificate.SharedKeys.v26354, maskMove44), (EN.Certificate.SharedKeys.v27082, maskMove69), (EN.Certificate.SharedKeys.v27160, maskMove45), (EN.Certificate.SharedKeys.v24895, maskMove82), (EN.Certificate.SharedKeys.v24996, maskMove95), (EN.Certificate.SharedKeys.v27309, maskMove71), (EN.Certificate.SharedKeys.v27353, maskMove96), (EN.Certificate.SharedKeys.v28560, maskMove83), (EN.Certificate.SharedKeys.v28626, maskMove52), (EN.Certificate.SharedKeys.v29233, maskMove73), (EN.Certificate.SharedKeys.v29311, maskMove53), (EN.Certificate.SharedKeys.v27944, maskMove84), (EN.Certificate.SharedKeys.v28003, maskMove56), (EN.Certificate.SharedKeys.v29377, maskMove75), (EN.Certificate.SharedKeys.v29455, maskMove57), (EN.Certificate.SharedKeys.v30015, maskMove85), (EN.Certificate.SharedKeys.v30058, maskMove60), (EN.Certificate.SharedKeys.v30135, maskMove77), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1069651) 16777216, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05619, maskMove29), (EN.Certificate.SharedKeys.v18040, maskMove86), (EN.Certificate.SharedKeys.v18268, maskMove93), (EN.Certificate.SharedKeys.v19004, maskMove64), (EN.Certificate.SharedKeys.v19177, maskMove35), (EN.Certificate.SharedKeys.v22205, maskMove79), (EN.Certificate.SharedKeys.v22380, maskMove36), (EN.Certificate.SharedKeys.v22937, maskMove65), (EN.Certificate.SharedKeys.v23048, maskMove37), (EN.Certificate.SharedKeys.v25655, maskMove97), (EN.Certificate.SharedKeys.v25713, maskMove94), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26254, maskMove43), (EN.Certificate.SharedKeys.v26298, maskMove81), (EN.Certificate.SharedKeys.v26354, maskMove44), (EN.Certificate.SharedKeys.v27082, maskMove69), (EN.Certificate.SharedKeys.v27160, maskMove45), (EN.Certificate.SharedKeys.v27482, maskMove88), (EN.Certificate.SharedKeys.v27582, maskMove50), (EN.Certificate.SharedKeys.v27797, maskMove72), (EN.Certificate.SharedKeys.v27898, maskMove51), (EN.Certificate.SharedKeys.v28560, maskMove83), (EN.Certificate.SharedKeys.v28626, maskMove52), (EN.Certificate.SharedKeys.v29233, maskMove73), (EN.Certificate.SharedKeys.v29311, maskMove53), (EN.Certificate.SharedKeys.v29726, maskMove89), (EN.Certificate.SharedKeys.v29792, maskMove58), (EN.Certificate.SharedKeys.v29931, maskMove76), (EN.Certificate.SharedKeys.v29977, maskMove59), (EN.Certificate.SharedKeys.v30015, maskMove85), (EN.Certificate.SharedKeys.v30058, maskMove60), (EN.Certificate.SharedKeys.v30135, maskMove77), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-881959) 16777216, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05618, maskMove29), (EN.Certificate.SharedKeys.v18104, maskMove90), (EN.Certificate.SharedKeys.v18328, maskMove38), (EN.Certificate.SharedKeys.v22250, maskMove66), (EN.Certificate.SharedKeys.v22419, maskMove39), (EN.Certificate.SharedKeys.v19122, maskMove80), (EN.Certificate.SharedKeys.v19280, maskMove40), (EN.Certificate.SharedKeys.v22982, maskMove67), (EN.Certificate.SharedKeys.v23100, maskMove41), (EN.Certificate.SharedKeys.v25655, maskMove97), (EN.Certificate.SharedKeys.v25713, maskMove94), (EN.Certificate.SharedKeys.v26133, maskMove68), (EN.Certificate.SharedKeys.v26254, maskMove43), (EN.Certificate.SharedKeys.v26298, maskMove81), (EN.Certificate.SharedKeys.v26354, maskMove44), (EN.Certificate.SharedKeys.v27082, maskMove69), (EN.Certificate.SharedKeys.v27160, maskMove45), (EN.Certificate.SharedKeys.v27619, maskMove91), (EN.Certificate.SharedKeys.v27669, maskMove54), (EN.Certificate.SharedKeys.v28681, maskMove74), (EN.Certificate.SharedKeys.v28747, maskMove55), (EN.Certificate.SharedKeys.v27944, maskMove84), (EN.Certificate.SharedKeys.v28003, maskMove56), (EN.Certificate.SharedKeys.v29377, maskMove75), (EN.Certificate.SharedKeys.v29455, maskMove57), (EN.Certificate.SharedKeys.v29726, maskMove89), (EN.Certificate.SharedKeys.v29792, maskMove58), (EN.Certificate.SharedKeys.v29931, maskMove76), (EN.Certificate.SharedKeys.v29977, maskMove59), (EN.Certificate.SharedKeys.v30015, maskMove85), (EN.Certificate.SharedKeys.v30058, maskMove60), (EN.Certificate.SharedKeys.v30135, maskMove77), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (404157) 67108864, #[(⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05617, maskMove29), (EN.Certificate.SharedKeys.v24488, maskMove92), (EN.Certificate.SharedKeys.v24570, maskMove46), (EN.Certificate.SharedKeys.v24873, maskMove70), (EN.Certificate.SharedKeys.v24958, maskMove47), (EN.Certificate.SharedKeys.v24895, maskMove82), (EN.Certificate.SharedKeys.v24996, maskMove95), (EN.Certificate.SharedKeys.v27309, maskMove71), (EN.Certificate.SharedKeys.v27353, maskMove96), (EN.Certificate.SharedKeys.v27482, maskMove88), (EN.Certificate.SharedKeys.v27582, maskMove50), (EN.Certificate.SharedKeys.v27797, maskMove72), (EN.Certificate.SharedKeys.v27898, maskMove51), (EN.Certificate.SharedKeys.v28560, maskMove83), (EN.Certificate.SharedKeys.v28626, maskMove52), (EN.Certificate.SharedKeys.v29233, maskMove73), (EN.Certificate.SharedKeys.v29311, maskMove53), (EN.Certificate.SharedKeys.v27619, maskMove91), (EN.Certificate.SharedKeys.v27669, maskMove54), (EN.Certificate.SharedKeys.v28681, maskMove74), (EN.Certificate.SharedKeys.v28747, maskMove55), (EN.Certificate.SharedKeys.v27944, maskMove84), (EN.Certificate.SharedKeys.v28003, maskMove56), (EN.Certificate.SharedKeys.v29377, maskMove75), (EN.Certificate.SharedKeys.v29455, maskMove57), (EN.Certificate.SharedKeys.v29726, maskMove89), (EN.Certificate.SharedKeys.v29792, maskMove58), (EN.Certificate.SharedKeys.v29931, maskMove76), (EN.Certificate.SharedKeys.v29977, maskMove59), (EN.Certificate.SharedKeys.v30015, maskMove85), (EN.Certificate.SharedKeys.v30058, maskMove60), (EN.Certificate.SharedKeys.v30135, maskMove77), (EN.Certificate.SharedKeys.v30226, maskMove61)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-213693) 8388608, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05629, maskMove29), (EN.Certificate.SharedKeys.v16367, maskMove30), (EN.Certificate.SharedKeys.v17156, maskMove31), (EN.Certificate.SharedKeys.v17187, maskMove32), (EN.Certificate.SharedKeys.v18771, maskMove33), (EN.Certificate.SharedKeys.v18269, maskMove93), (EN.Certificate.SharedKeys.v19179, maskMove35), (EN.Certificate.SharedKeys.v22381, maskMove36), (EN.Certificate.SharedKeys.v23050, maskMove37), (EN.Certificate.SharedKeys.v18331, maskMove38), (EN.Certificate.SharedKeys.v22420, maskMove39), (EN.Certificate.SharedKeys.v19281, maskMove40), (EN.Certificate.SharedKeys.v23101, maskMove41), (EN.Certificate.SharedKeys.v25715, maskMove94), (EN.Certificate.SharedKeys.v26256, maskMove43), (EN.Certificate.SharedKeys.v26358, maskMove44), (EN.Certificate.SharedKeys.v27165, maskMove45), (EN.Certificate.SharedKeys.v24574, maskMove46), (EN.Certificate.SharedKeys.v24961, maskMove47), (EN.Certificate.SharedKeys.v24999, maskMove95), (EN.Certificate.SharedKeys.v27356, maskMove96), (EN.Certificate.SharedKeys.v27584, maskMove50), (EN.Certificate.SharedKeys.v27901, maskMove51), (EN.Certificate.SharedKeys.v28630, maskMove52), (EN.Certificate.SharedKeys.v29316, maskMove53), (EN.Certificate.SharedKeys.v27672, maskMove54), (EN.Certificate.SharedKeys.v28751, maskMove55), (EN.Certificate.SharedKeys.v28007, maskMove56), (EN.Certificate.SharedKeys.v29460, maskMove57), (EN.Certificate.SharedKeys.v29796, maskMove58), (EN.Certificate.SharedKeys.v29979, maskMove59), (EN.Certificate.SharedKeys.v30060, maskMove60), (EN.Certificate.SharedKeys.v30227, maskMove61)]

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

end EN.Certificate.ReplayDegreeRows.Rows05968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05984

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
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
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
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  level := 5
  source := 2429
  destination := 2429
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 133501
  destination := 6843
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 657789
  destination := 43823
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3421
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-387581) 16777216, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05628, maskMove0), (EN.Certificate.SharedKeys.v16922, maskMove1), (EN.Certificate.SharedKeys.v17156, maskMove2), (EN.Certificate.SharedKeys.v18658, maskMove3), (EN.Certificate.SharedKeys.v18771, maskMove4), (EN.Certificate.SharedKeys.v19005, maskMove5), (EN.Certificate.SharedKeys.v19179, maskMove6), (EN.Certificate.SharedKeys.v22938, maskMove7), (EN.Certificate.SharedKeys.v23050, maskMove8), (EN.Certificate.SharedKeys.v22251, maskMove9), (EN.Certificate.SharedKeys.v22420, maskMove10), (EN.Certificate.SharedKeys.v22983, maskMove11), (EN.Certificate.SharedKeys.v23101, maskMove12), (EN.Certificate.SharedKeys.v26135, maskMove13), (EN.Certificate.SharedKeys.v26256, maskMove14), (EN.Certificate.SharedKeys.v27087, maskMove15), (EN.Certificate.SharedKeys.v27165, maskMove16), (EN.Certificate.SharedKeys.v24876, maskMove17), (EN.Certificate.SharedKeys.v24961, maskMove18), (EN.Certificate.SharedKeys.v27312, maskMove19), (EN.Certificate.SharedKeys.v27356, maskMove20), (EN.Certificate.SharedKeys.v27799, maskMove21), (EN.Certificate.SharedKeys.v27901, maskMove22), (EN.Certificate.SharedKeys.v29238, maskMove23), (EN.Certificate.SharedKeys.v29316, maskMove24), (EN.Certificate.SharedKeys.v28685, maskMove25), (EN.Certificate.SharedKeys.v28751, maskMove26), (EN.Certificate.SharedKeys.v29382, maskMove27), (EN.Certificate.SharedKeys.v29460, maskMove28), (EN.Certificate.SharedKeys.v29933, maskMove29), (EN.Certificate.SharedKeys.v29979, maskMove30), (EN.Certificate.SharedKeys.v30136, maskMove31), (EN.Certificate.SharedKeys.v30227, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4720745) 67108864, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05627, maskMove0), (EN.Certificate.SharedKeys.v16955, maskMove33), (EN.Certificate.SharedKeys.v17187, maskMove34), (EN.Certificate.SharedKeys.v18658, maskMove3), (EN.Certificate.SharedKeys.v18771, maskMove4), (EN.Certificate.SharedKeys.v22206, maskMove35), (EN.Certificate.SharedKeys.v22381, maskMove36), (EN.Certificate.SharedKeys.v22938, maskMove7), (EN.Certificate.SharedKeys.v23050, maskMove8), (EN.Certificate.SharedKeys.v19123, maskMove37), (EN.Certificate.SharedKeys.v19281, maskMove38), (EN.Certificate.SharedKeys.v22983, maskMove11), (EN.Certificate.SharedKeys.v23101, maskMove12), (EN.Certificate.SharedKeys.v26300, maskMove39), (EN.Certificate.SharedKeys.v26358, maskMove40), (EN.Certificate.SharedKeys.v27087, maskMove15), (EN.Certificate.SharedKeys.v27165, maskMove16), (EN.Certificate.SharedKeys.v24898, maskMove41), (EN.Certificate.SharedKeys.v24999, maskMove42), (EN.Certificate.SharedKeys.v27312, maskMove19), (EN.Certificate.SharedKeys.v27356, maskMove20), (EN.Certificate.SharedKeys.v28564, maskMove43), (EN.Certificate.SharedKeys.v28630, maskMove44), (EN.Certificate.SharedKeys.v29238, maskMove23), (EN.Certificate.SharedKeys.v29316, maskMove24), (EN.Certificate.SharedKeys.v27947, maskMove45), (EN.Certificate.SharedKeys.v28007, maskMove46), (EN.Certificate.SharedKeys.v29382, maskMove27), (EN.Certificate.SharedKeys.v29460, maskMove28), (EN.Certificate.SharedKeys.v30017, maskMove47), (EN.Certificate.SharedKeys.v30060, maskMove48), (EN.Certificate.SharedKeys.v30136, maskMove31), (EN.Certificate.SharedKeys.v30227, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6358347) 33554432, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05626, maskMove0), (EN.Certificate.SharedKeys.v18043, maskMove49), (EN.Certificate.SharedKeys.v18269, maskMove50), (EN.Certificate.SharedKeys.v19005, maskMove5), (EN.Certificate.SharedKeys.v19179, maskMove6), (EN.Certificate.SharedKeys.v22206, maskMove35), (EN.Certificate.SharedKeys.v22381, maskMove36), (EN.Certificate.SharedKeys.v22938, maskMove7), (EN.Certificate.SharedKeys.v23050, maskMove8), (EN.Certificate.SharedKeys.v25658, maskMove51), (EN.Certificate.SharedKeys.v25715, maskMove52), (EN.Certificate.SharedKeys.v26135, maskMove13), (EN.Certificate.SharedKeys.v26256, maskMove14), (EN.Certificate.SharedKeys.v26300, maskMove39), (EN.Certificate.SharedKeys.v26358, maskMove40), (EN.Certificate.SharedKeys.v27087, maskMove15), (EN.Certificate.SharedKeys.v27165, maskMove16), (EN.Certificate.SharedKeys.v27484, maskMove53), (EN.Certificate.SharedKeys.v27584, maskMove54), (EN.Certificate.SharedKeys.v27799, maskMove21), (EN.Certificate.SharedKeys.v27901, maskMove22), (EN.Certificate.SharedKeys.v28564, maskMove43), (EN.Certificate.SharedKeys.v28630, maskMove44), (EN.Certificate.SharedKeys.v29238, maskMove23), (EN.Certificate.SharedKeys.v29316, maskMove24), (EN.Certificate.SharedKeys.v29730, maskMove55), (EN.Certificate.SharedKeys.v29796, maskMove56), (EN.Certificate.SharedKeys.v29933, maskMove29), (EN.Certificate.SharedKeys.v29979, maskMove30), (EN.Certificate.SharedKeys.v30017, maskMove47), (EN.Certificate.SharedKeys.v30060, maskMove48), (EN.Certificate.SharedKeys.v30136, maskMove31), (EN.Certificate.SharedKeys.v30227, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-7972733) 67108864, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05625, maskMove0), (EN.Certificate.SharedKeys.v18107, maskMove57), (EN.Certificate.SharedKeys.v18331, maskMove58), (EN.Certificate.SharedKeys.v22251, maskMove9), (EN.Certificate.SharedKeys.v22420, maskMove10), (EN.Certificate.SharedKeys.v19123, maskMove37), (EN.Certificate.SharedKeys.v19281, maskMove38), (EN.Certificate.SharedKeys.v22983, maskMove11), (EN.Certificate.SharedKeys.v23101, maskMove12), (EN.Certificate.SharedKeys.v25658, maskMove51), (EN.Certificate.SharedKeys.v25715, maskMove52), (EN.Certificate.SharedKeys.v26135, maskMove13), (EN.Certificate.SharedKeys.v26256, maskMove14), (EN.Certificate.SharedKeys.v26300, maskMove39), (EN.Certificate.SharedKeys.v26358, maskMove40), (EN.Certificate.SharedKeys.v27087, maskMove15), (EN.Certificate.SharedKeys.v27165, maskMove16), (EN.Certificate.SharedKeys.v27621, maskMove59), (EN.Certificate.SharedKeys.v27672, maskMove60), (EN.Certificate.SharedKeys.v28685, maskMove25), (EN.Certificate.SharedKeys.v28751, maskMove26), (EN.Certificate.SharedKeys.v27947, maskMove45), (EN.Certificate.SharedKeys.v28007, maskMove46), (EN.Certificate.SharedKeys.v29382, maskMove27), (EN.Certificate.SharedKeys.v29460, maskMove28), (EN.Certificate.SharedKeys.v29730, maskMove55), (EN.Certificate.SharedKeys.v29796, maskMove56), (EN.Certificate.SharedKeys.v29933, maskMove29), (EN.Certificate.SharedKeys.v29979, maskMove30), (EN.Certificate.SharedKeys.v30017, maskMove47), (EN.Certificate.SharedKeys.v30060, maskMove48), (EN.Certificate.SharedKeys.v30136, maskMove31), (EN.Certificate.SharedKeys.v30227, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4932589) 67108864, #[(⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05624, maskMove0), (EN.Certificate.SharedKeys.v24491, maskMove61), (EN.Certificate.SharedKeys.v24574, maskMove62), (EN.Certificate.SharedKeys.v24876, maskMove17), (EN.Certificate.SharedKeys.v24961, maskMove18), (EN.Certificate.SharedKeys.v24898, maskMove41), (EN.Certificate.SharedKeys.v24999, maskMove42), (EN.Certificate.SharedKeys.v27312, maskMove19), (EN.Certificate.SharedKeys.v27356, maskMove20), (EN.Certificate.SharedKeys.v27484, maskMove53), (EN.Certificate.SharedKeys.v27584, maskMove54), (EN.Certificate.SharedKeys.v27799, maskMove21), (EN.Certificate.SharedKeys.v27901, maskMove22), (EN.Certificate.SharedKeys.v28564, maskMove43), (EN.Certificate.SharedKeys.v28630, maskMove44), (EN.Certificate.SharedKeys.v29238, maskMove23), (EN.Certificate.SharedKeys.v29316, maskMove24), (EN.Certificate.SharedKeys.v27621, maskMove59), (EN.Certificate.SharedKeys.v27672, maskMove60), (EN.Certificate.SharedKeys.v28685, maskMove25), (EN.Certificate.SharedKeys.v28751, maskMove26), (EN.Certificate.SharedKeys.v27947, maskMove45), (EN.Certificate.SharedKeys.v28007, maskMove46), (EN.Certificate.SharedKeys.v29382, maskMove27), (EN.Certificate.SharedKeys.v29460, maskMove28), (EN.Certificate.SharedKeys.v29730, maskMove55), (EN.Certificate.SharedKeys.v29796, maskMove56), (EN.Certificate.SharedKeys.v29933, maskMove29), (EN.Certificate.SharedKeys.v29979, maskMove30), (EN.Certificate.SharedKeys.v30017, maskMove47), (EN.Certificate.SharedKeys.v30060, maskMove48), (EN.Certificate.SharedKeys.v30136, maskMove31), (EN.Certificate.SharedKeys.v30227, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1865263) 67108864, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05636, maskMove0), (EN.Certificate.SharedKeys.v16368, maskMove63), (EN.Certificate.SharedKeys.v17157, maskMove2), (EN.Certificate.SharedKeys.v17189, maskMove34), (EN.Certificate.SharedKeys.v18773, maskMove4), (EN.Certificate.SharedKeys.v18270, maskMove50), (EN.Certificate.SharedKeys.v19180, maskMove6), (EN.Certificate.SharedKeys.v22382, maskMove36), (EN.Certificate.SharedKeys.v23051, maskMove8), (EN.Certificate.SharedKeys.v18329, maskMove58), (EN.Certificate.SharedKeys.v22422, maskMove10), (EN.Certificate.SharedKeys.v19283, maskMove38), (EN.Certificate.SharedKeys.v23104, maskMove12), (EN.Certificate.SharedKeys.v25714, maskMove52), (EN.Certificate.SharedKeys.v26257, maskMove14), (EN.Certificate.SharedKeys.v26360, maskMove40), (EN.Certificate.SharedKeys.v27166, maskMove16), (EN.Certificate.SharedKeys.v24575, maskMove62), (EN.Certificate.SharedKeys.v24962, maskMove18), (EN.Certificate.SharedKeys.v25002, maskMove42), (EN.Certificate.SharedKeys.v27357, maskMove20), (EN.Certificate.SharedKeys.v27585, maskMove54), (EN.Certificate.SharedKeys.v27902, maskMove22), (EN.Certificate.SharedKeys.v28631, maskMove44), (EN.Certificate.SharedKeys.v29317, maskMove24), (EN.Certificate.SharedKeys.v27674, maskMove60), (EN.Certificate.SharedKeys.v28753, maskMove26), (EN.Certificate.SharedKeys.v28009, maskMove46), (EN.Certificate.SharedKeys.v29462, maskMove28), (EN.Certificate.SharedKeys.v29797, maskMove56), (EN.Certificate.SharedKeys.v29980, maskMove30), (EN.Certificate.SharedKeys.v30062, maskMove48), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (302599) 16777216, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05635, maskMove0), (EN.Certificate.SharedKeys.v16927, maskMove1), (EN.Certificate.SharedKeys.v17157, maskMove2), (EN.Certificate.SharedKeys.v18660, maskMove3), (EN.Certificate.SharedKeys.v18773, maskMove4), (EN.Certificate.SharedKeys.v19006, maskMove5), (EN.Certificate.SharedKeys.v19180, maskMove6), (EN.Certificate.SharedKeys.v22939, maskMove7), (EN.Certificate.SharedKeys.v23051, maskMove8), (EN.Certificate.SharedKeys.v22253, maskMove9), (EN.Certificate.SharedKeys.v22422, maskMove10), (EN.Certificate.SharedKeys.v22987, maskMove11), (EN.Certificate.SharedKeys.v23104, maskMove12), (EN.Certificate.SharedKeys.v26136, maskMove13), (EN.Certificate.SharedKeys.v26257, maskMove14), (EN.Certificate.SharedKeys.v27088, maskMove15), (EN.Certificate.SharedKeys.v27166, maskMove16), (EN.Certificate.SharedKeys.v24878, maskMove17), (EN.Certificate.SharedKeys.v24962, maskMove18), (EN.Certificate.SharedKeys.v27314, maskMove19), (EN.Certificate.SharedKeys.v27357, maskMove20), (EN.Certificate.SharedKeys.v27800, maskMove21), (EN.Certificate.SharedKeys.v27902, maskMove22), (EN.Certificate.SharedKeys.v29239, maskMove23), (EN.Certificate.SharedKeys.v29317, maskMove24), (EN.Certificate.SharedKeys.v28687, maskMove25), (EN.Certificate.SharedKeys.v28753, maskMove26), (EN.Certificate.SharedKeys.v29384, maskMove27), (EN.Certificate.SharedKeys.v29462, maskMove28), (EN.Certificate.SharedKeys.v29934, maskMove29), (EN.Certificate.SharedKeys.v29980, maskMove30), (EN.Certificate.SharedKeys.v30137, maskMove31), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-66809) 16777216, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05634, maskMove0), (EN.Certificate.SharedKeys.v16958, maskMove33), (EN.Certificate.SharedKeys.v17189, maskMove34), (EN.Certificate.SharedKeys.v18660, maskMove3), (EN.Certificate.SharedKeys.v18773, maskMove4), (EN.Certificate.SharedKeys.v22207, maskMove35), (EN.Certificate.SharedKeys.v22382, maskMove36), (EN.Certificate.SharedKeys.v22939, maskMove7), (EN.Certificate.SharedKeys.v23051, maskMove8), (EN.Certificate.SharedKeys.v19126, maskMove37), (EN.Certificate.SharedKeys.v19283, maskMove38), (EN.Certificate.SharedKeys.v22987, maskMove11), (EN.Certificate.SharedKeys.v23104, maskMove12), (EN.Certificate.SharedKeys.v26302, maskMove39), (EN.Certificate.SharedKeys.v26360, maskMove40), (EN.Certificate.SharedKeys.v27088, maskMove15), (EN.Certificate.SharedKeys.v27166, maskMove16), (EN.Certificate.SharedKeys.v24901, maskMove41), (EN.Certificate.SharedKeys.v25002, maskMove42), (EN.Certificate.SharedKeys.v27314, maskMove19), (EN.Certificate.SharedKeys.v27357, maskMove20), (EN.Certificate.SharedKeys.v28565, maskMove43), (EN.Certificate.SharedKeys.v28631, maskMove44), (EN.Certificate.SharedKeys.v29239, maskMove23), (EN.Certificate.SharedKeys.v29317, maskMove24), (EN.Certificate.SharedKeys.v27951, maskMove45), (EN.Certificate.SharedKeys.v28009, maskMove46), (EN.Certificate.SharedKeys.v29384, maskMove27), (EN.Certificate.SharedKeys.v29462, maskMove28), (EN.Certificate.SharedKeys.v30019, maskMove47), (EN.Certificate.SharedKeys.v30062, maskMove48), (EN.Certificate.SharedKeys.v30137, maskMove31), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-300749) 16777216, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05633, maskMove0), (EN.Certificate.SharedKeys.v18044, maskMove49), (EN.Certificate.SharedKeys.v18270, maskMove50), (EN.Certificate.SharedKeys.v19006, maskMove5), (EN.Certificate.SharedKeys.v19180, maskMove6), (EN.Certificate.SharedKeys.v22207, maskMove35), (EN.Certificate.SharedKeys.v22382, maskMove36), (EN.Certificate.SharedKeys.v22939, maskMove7), (EN.Certificate.SharedKeys.v23051, maskMove8), (EN.Certificate.SharedKeys.v25657, maskMove51), (EN.Certificate.SharedKeys.v25714, maskMove52), (EN.Certificate.SharedKeys.v26136, maskMove13), (EN.Certificate.SharedKeys.v26257, maskMove14), (EN.Certificate.SharedKeys.v26302, maskMove39), (EN.Certificate.SharedKeys.v26360, maskMove40), (EN.Certificate.SharedKeys.v27088, maskMove15), (EN.Certificate.SharedKeys.v27166, maskMove16), (EN.Certificate.SharedKeys.v27485, maskMove53), (EN.Certificate.SharedKeys.v27585, maskMove54), (EN.Certificate.SharedKeys.v27800, maskMove21), (EN.Certificate.SharedKeys.v27902, maskMove22), (EN.Certificate.SharedKeys.v28565, maskMove43), (EN.Certificate.SharedKeys.v28631, maskMove44), (EN.Certificate.SharedKeys.v29239, maskMove23), (EN.Certificate.SharedKeys.v29317, maskMove24), (EN.Certificate.SharedKeys.v29731, maskMove55), (EN.Certificate.SharedKeys.v29797, maskMove56), (EN.Certificate.SharedKeys.v29934, maskMove29), (EN.Certificate.SharedKeys.v29980, maskMove30), (EN.Certificate.SharedKeys.v30019, maskMove47), (EN.Certificate.SharedKeys.v30062, maskMove48), (EN.Certificate.SharedKeys.v30137, maskMove31), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3961989) 67108864, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05632, maskMove0), (EN.Certificate.SharedKeys.v18105, maskMove57), (EN.Certificate.SharedKeys.v18329, maskMove58), (EN.Certificate.SharedKeys.v22253, maskMove9), (EN.Certificate.SharedKeys.v22422, maskMove10), (EN.Certificate.SharedKeys.v19126, maskMove37), (EN.Certificate.SharedKeys.v19283, maskMove38), (EN.Certificate.SharedKeys.v22987, maskMove11), (EN.Certificate.SharedKeys.v23104, maskMove12), (EN.Certificate.SharedKeys.v25657, maskMove51), (EN.Certificate.SharedKeys.v25714, maskMove52), (EN.Certificate.SharedKeys.v26136, maskMove13), (EN.Certificate.SharedKeys.v26257, maskMove14), (EN.Certificate.SharedKeys.v26302, maskMove39), (EN.Certificate.SharedKeys.v26360, maskMove40), (EN.Certificate.SharedKeys.v27088, maskMove15), (EN.Certificate.SharedKeys.v27166, maskMove16), (EN.Certificate.SharedKeys.v27625, maskMove59), (EN.Certificate.SharedKeys.v27674, maskMove60), (EN.Certificate.SharedKeys.v28687, maskMove25), (EN.Certificate.SharedKeys.v28753, maskMove26), (EN.Certificate.SharedKeys.v27951, maskMove45), (EN.Certificate.SharedKeys.v28009, maskMove46), (EN.Certificate.SharedKeys.v29384, maskMove27), (EN.Certificate.SharedKeys.v29462, maskMove28), (EN.Certificate.SharedKeys.v29731, maskMove55), (EN.Certificate.SharedKeys.v29797, maskMove56), (EN.Certificate.SharedKeys.v29934, maskMove29), (EN.Certificate.SharedKeys.v29980, maskMove30), (EN.Certificate.SharedKeys.v30019, maskMove47), (EN.Certificate.SharedKeys.v30062, maskMove48), (EN.Certificate.SharedKeys.v30137, maskMove31), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2621383) 67108864, #[(⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05631, maskMove0), (EN.Certificate.SharedKeys.v24492, maskMove61), (EN.Certificate.SharedKeys.v24575, maskMove62), (EN.Certificate.SharedKeys.v24878, maskMove17), (EN.Certificate.SharedKeys.v24962, maskMove18), (EN.Certificate.SharedKeys.v24901, maskMove41), (EN.Certificate.SharedKeys.v25002, maskMove42), (EN.Certificate.SharedKeys.v27314, maskMove19), (EN.Certificate.SharedKeys.v27357, maskMove20), (EN.Certificate.SharedKeys.v27485, maskMove53), (EN.Certificate.SharedKeys.v27585, maskMove54), (EN.Certificate.SharedKeys.v27800, maskMove21), (EN.Certificate.SharedKeys.v27902, maskMove22), (EN.Certificate.SharedKeys.v28565, maskMove43), (EN.Certificate.SharedKeys.v28631, maskMove44), (EN.Certificate.SharedKeys.v29239, maskMove23), (EN.Certificate.SharedKeys.v29317, maskMove24), (EN.Certificate.SharedKeys.v27625, maskMove59), (EN.Certificate.SharedKeys.v27674, maskMove60), (EN.Certificate.SharedKeys.v28687, maskMove25), (EN.Certificate.SharedKeys.v28753, maskMove26), (EN.Certificate.SharedKeys.v27951, maskMove45), (EN.Certificate.SharedKeys.v28009, maskMove46), (EN.Certificate.SharedKeys.v29384, maskMove27), (EN.Certificate.SharedKeys.v29462, maskMove28), (EN.Certificate.SharedKeys.v29731, maskMove55), (EN.Certificate.SharedKeys.v29797, maskMove56), (EN.Certificate.SharedKeys.v29934, maskMove29), (EN.Certificate.SharedKeys.v29980, maskMove30), (EN.Certificate.SharedKeys.v30019, maskMove47), (EN.Certificate.SharedKeys.v30062, maskMove48), (EN.Certificate.SharedKeys.v30137, maskMove31), (EN.Certificate.SharedKeys.v30228, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2457657) 67108864, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05643, maskMove0), (EN.Certificate.SharedKeys.v16369, maskMove63), (EN.Certificate.SharedKeys.v17158, maskMove2), (EN.Certificate.SharedKeys.v17188, maskMove34), (EN.Certificate.SharedKeys.v18775, maskMove4), (EN.Certificate.SharedKeys.v18269, maskMove64), (EN.Certificate.SharedKeys.v19182, maskMove6), (EN.Certificate.SharedKeys.v22383, maskMove36), (EN.Certificate.SharedKeys.v23054, maskMove8), (EN.Certificate.SharedKeys.v18332, maskMove58), (EN.Certificate.SharedKeys.v22421, maskMove10), (EN.Certificate.SharedKeys.v19282, maskMove38), (EN.Certificate.SharedKeys.v23102, maskMove12), (EN.Certificate.SharedKeys.v25715, maskMove65), (EN.Certificate.SharedKeys.v26260, maskMove14), (EN.Certificate.SharedKeys.v26359, maskMove40), (EN.Certificate.SharedKeys.v27167, maskMove16), (EN.Certificate.SharedKeys.v24576, maskMove62), (EN.Certificate.SharedKeys.v24964, maskMove18), (EN.Certificate.SharedKeys.v25001, maskMove42), (EN.Certificate.SharedKeys.v27360, maskMove20), (EN.Certificate.SharedKeys.v27588, maskMove54), (EN.Certificate.SharedKeys.v27905, maskMove22), (EN.Certificate.SharedKeys.v28632, maskMove44), (EN.Certificate.SharedKeys.v29318, maskMove24), (EN.Certificate.SharedKeys.v27673, maskMove60), (EN.Certificate.SharedKeys.v28752, maskMove26), (EN.Certificate.SharedKeys.v28008, maskMove46), (EN.Certificate.SharedKeys.v29461, maskMove28), (EN.Certificate.SharedKeys.v29798, maskMove56), (EN.Certificate.SharedKeys.v29981, maskMove30), (EN.Certificate.SharedKeys.v30061, maskMove48), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (370411) 4194304, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05642, maskMove0), (EN.Certificate.SharedKeys.v16931, maskMove66), (EN.Certificate.SharedKeys.v17158, maskMove2), (EN.Certificate.SharedKeys.v18662, maskMove3), (EN.Certificate.SharedKeys.v18775, maskMove4), (EN.Certificate.SharedKeys.v19007, maskMove5), (EN.Certificate.SharedKeys.v19182, maskMove6), (EN.Certificate.SharedKeys.v22941, maskMove7), (EN.Certificate.SharedKeys.v23054, maskMove8), (EN.Certificate.SharedKeys.v22252, maskMove9), (EN.Certificate.SharedKeys.v22421, maskMove10), (EN.Certificate.SharedKeys.v22985, maskMove11), (EN.Certificate.SharedKeys.v23102, maskMove12), (EN.Certificate.SharedKeys.v26139, maskMove13), (EN.Certificate.SharedKeys.v26260, maskMove14), (EN.Certificate.SharedKeys.v27089, maskMove15), (EN.Certificate.SharedKeys.v27167, maskMove16), (EN.Certificate.SharedKeys.v24879, maskMove17), (EN.Certificate.SharedKeys.v24964, maskMove18), (EN.Certificate.SharedKeys.v27316, maskMove19), (EN.Certificate.SharedKeys.v27360, maskMove20), (EN.Certificate.SharedKeys.v27803, maskMove21), (EN.Certificate.SharedKeys.v27905, maskMove22), (EN.Certificate.SharedKeys.v29240, maskMove23), (EN.Certificate.SharedKeys.v29318, maskMove24), (EN.Certificate.SharedKeys.v28686, maskMove25), (EN.Certificate.SharedKeys.v28752, maskMove26), (EN.Certificate.SharedKeys.v29383, maskMove27), (EN.Certificate.SharedKeys.v29461, maskMove28), (EN.Certificate.SharedKeys.v29935, maskMove29), (EN.Certificate.SharedKeys.v29981, maskMove30), (EN.Certificate.SharedKeys.v30138, maskMove31), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3228819) 33554432, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05641, maskMove0), (EN.Certificate.SharedKeys.v16956, maskMove33), (EN.Certificate.SharedKeys.v17188, maskMove34), (EN.Certificate.SharedKeys.v18662, maskMove3), (EN.Certificate.SharedKeys.v18775, maskMove4), (EN.Certificate.SharedKeys.v22208, maskMove35), (EN.Certificate.SharedKeys.v22383, maskMove36), (EN.Certificate.SharedKeys.v22941, maskMove7), (EN.Certificate.SharedKeys.v23054, maskMove8), (EN.Certificate.SharedKeys.v19125, maskMove37), (EN.Certificate.SharedKeys.v19282, maskMove38), (EN.Certificate.SharedKeys.v22985, maskMove11), (EN.Certificate.SharedKeys.v23102, maskMove12), (EN.Certificate.SharedKeys.v26301, maskMove39), (EN.Certificate.SharedKeys.v26359, maskMove40), (EN.Certificate.SharedKeys.v27089, maskMove15), (EN.Certificate.SharedKeys.v27167, maskMove16), (EN.Certificate.SharedKeys.v24900, maskMove41), (EN.Certificate.SharedKeys.v25001, maskMove42), (EN.Certificate.SharedKeys.v27316, maskMove19), (EN.Certificate.SharedKeys.v27360, maskMove20), (EN.Certificate.SharedKeys.v28566, maskMove43), (EN.Certificate.SharedKeys.v28632, maskMove44), (EN.Certificate.SharedKeys.v29240, maskMove23), (EN.Certificate.SharedKeys.v29318, maskMove24), (EN.Certificate.SharedKeys.v27948, maskMove45), (EN.Certificate.SharedKeys.v28008, maskMove46), (EN.Certificate.SharedKeys.v29383, maskMove27), (EN.Certificate.SharedKeys.v29461, maskMove28), (EN.Certificate.SharedKeys.v30018, maskMove47), (EN.Certificate.SharedKeys.v30061, maskMove48), (EN.Certificate.SharedKeys.v30138, maskMove31), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6729349) 33554432, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05640, maskMove0), (EN.Certificate.SharedKeys.v18041, maskMove49), (EN.Certificate.SharedKeys.v18269, maskMove64), (EN.Certificate.SharedKeys.v19007, maskMove5), (EN.Certificate.SharedKeys.v19182, maskMove6), (EN.Certificate.SharedKeys.v22208, maskMove35), (EN.Certificate.SharedKeys.v22383, maskMove36), (EN.Certificate.SharedKeys.v22941, maskMove7), (EN.Certificate.SharedKeys.v23054, maskMove8), (EN.Certificate.SharedKeys.v25656, maskMove67), (EN.Certificate.SharedKeys.v25715, maskMove65), (EN.Certificate.SharedKeys.v26139, maskMove13), (EN.Certificate.SharedKeys.v26260, maskMove14), (EN.Certificate.SharedKeys.v26301, maskMove39), (EN.Certificate.SharedKeys.v26359, maskMove40), (EN.Certificate.SharedKeys.v27089, maskMove15), (EN.Certificate.SharedKeys.v27167, maskMove16), (EN.Certificate.SharedKeys.v27488, maskMove53), (EN.Certificate.SharedKeys.v27588, maskMove54), (EN.Certificate.SharedKeys.v27803, maskMove21), (EN.Certificate.SharedKeys.v27905, maskMove22), (EN.Certificate.SharedKeys.v28566, maskMove43), (EN.Certificate.SharedKeys.v28632, maskMove44), (EN.Certificate.SharedKeys.v29240, maskMove23), (EN.Certificate.SharedKeys.v29318, maskMove24), (EN.Certificate.SharedKeys.v29732, maskMove55), (EN.Certificate.SharedKeys.v29798, maskMove56), (EN.Certificate.SharedKeys.v29935, maskMove29), (EN.Certificate.SharedKeys.v29981, maskMove30), (EN.Certificate.SharedKeys.v30018, maskMove47), (EN.Certificate.SharedKeys.v30061, maskMove48), (EN.Certificate.SharedKeys.v30138, maskMove31), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-12956811) 67108864, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05639, maskMove0), (EN.Certificate.SharedKeys.v18108, maskMove57), (EN.Certificate.SharedKeys.v18332, maskMove58), (EN.Certificate.SharedKeys.v22252, maskMove9), (EN.Certificate.SharedKeys.v22421, maskMove10), (EN.Certificate.SharedKeys.v19125, maskMove37), (EN.Certificate.SharedKeys.v19282, maskMove38), (EN.Certificate.SharedKeys.v22985, maskMove11), (EN.Certificate.SharedKeys.v23102, maskMove12), (EN.Certificate.SharedKeys.v25656, maskMove67), (EN.Certificate.SharedKeys.v25715, maskMove65), (EN.Certificate.SharedKeys.v26139, maskMove13), (EN.Certificate.SharedKeys.v26260, maskMove14), (EN.Certificate.SharedKeys.v26301, maskMove39), (EN.Certificate.SharedKeys.v26359, maskMove40), (EN.Certificate.SharedKeys.v27089, maskMove15), (EN.Certificate.SharedKeys.v27167, maskMove16), (EN.Certificate.SharedKeys.v27622, maskMove59), (EN.Certificate.SharedKeys.v27673, maskMove60), (EN.Certificate.SharedKeys.v28686, maskMove25), (EN.Certificate.SharedKeys.v28752, maskMove26), (EN.Certificate.SharedKeys.v27948, maskMove45), (EN.Certificate.SharedKeys.v28008, maskMove46), (EN.Certificate.SharedKeys.v29383, maskMove27), (EN.Certificate.SharedKeys.v29461, maskMove28), (EN.Certificate.SharedKeys.v29732, maskMove55), (EN.Certificate.SharedKeys.v29798, maskMove56), (EN.Certificate.SharedKeys.v29935, maskMove29), (EN.Certificate.SharedKeys.v29981, maskMove30), (EN.Certificate.SharedKeys.v30018, maskMove47), (EN.Certificate.SharedKeys.v30061, maskMove48), (EN.Certificate.SharedKeys.v30138, maskMove31), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows05984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06000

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
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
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
  level := 3
  source := 221
  destination := 221
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 941
  destination := 701
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 957
  destination := 957
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2989
  destination := 1883
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 3005
  destination := 1917
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9149
  destination := 1917
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11197
  destination := 6011
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17325
  destination := 1885
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17341
  destination := 5950
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19373
  destination := 6010
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19389
  destination := 6014
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25517
  destination := 2014
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25533
  destination := 6014
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27565
  destination := 7101
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27581
  destination := 7103
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8893
  destination := 1883
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17085
  destination := 1885
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 19133
  destination := 2014
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25277
  destination := 6010
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27325
  destination := 7101
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 8877
  destination := 762
  witness := ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25261
  destination := 1916
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2733
  destination := 762
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19117
  destination := 1916
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17069
  destination := 1749
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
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
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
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
  source := 1051997
  destination := 42233
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1183069
  destination := 44405
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18781
  destination := 2926
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149853
  destination := 39541
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 543069
  destination := 7094
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674141
  destination := 43900
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 133469
  destination := 6827
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657757
  destination := 43815
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 526685
  destination := 6829
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 10925
  destination := 5941
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1313313) 67108864, #[(⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05638, maskMove0), (EN.Certificate.SharedKeys.v24493, maskMove1), (EN.Certificate.SharedKeys.v24576, maskMove2), (EN.Certificate.SharedKeys.v24879, maskMove3), (EN.Certificate.SharedKeys.v24964, maskMove4), (EN.Certificate.SharedKeys.v24900, maskMove5), (EN.Certificate.SharedKeys.v25001, maskMove6), (EN.Certificate.SharedKeys.v27316, maskMove7), (EN.Certificate.SharedKeys.v27360, maskMove8), (EN.Certificate.SharedKeys.v27488, maskMove9), (EN.Certificate.SharedKeys.v27588, maskMove10), (EN.Certificate.SharedKeys.v27803, maskMove11), (EN.Certificate.SharedKeys.v27905, maskMove12), (EN.Certificate.SharedKeys.v28566, maskMove13), (EN.Certificate.SharedKeys.v28632, maskMove14), (EN.Certificate.SharedKeys.v29240, maskMove15), (EN.Certificate.SharedKeys.v29318, maskMove16), (EN.Certificate.SharedKeys.v27622, maskMove17), (EN.Certificate.SharedKeys.v27673, maskMove18), (EN.Certificate.SharedKeys.v28686, maskMove19), (EN.Certificate.SharedKeys.v28752, maskMove20), (EN.Certificate.SharedKeys.v27948, maskMove21), (EN.Certificate.SharedKeys.v28008, maskMove22), (EN.Certificate.SharedKeys.v29383, maskMove23), (EN.Certificate.SharedKeys.v29461, maskMove24), (EN.Certificate.SharedKeys.v29732, maskMove25), (EN.Certificate.SharedKeys.v29798, maskMove26), (EN.Certificate.SharedKeys.v29935, maskMove27), (EN.Certificate.SharedKeys.v29981, maskMove28), (EN.Certificate.SharedKeys.v30018, maskMove29), (EN.Certificate.SharedKeys.v30061, maskMove30), (EN.Certificate.SharedKeys.v30138, maskMove31), (EN.Certificate.SharedKeys.v30229, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1429767) 33554432, #[(⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02634, maskMove33), (EN.Certificate.SharedKeys.v05650, maskMove34), (EN.Certificate.SharedKeys.v07652, maskMove35), (EN.Certificate.SharedKeys.v09712, maskMove36), (EN.Certificate.SharedKeys.v10535, maskMove37), (EN.Certificate.SharedKeys.v07827, maskMove38), (EN.Certificate.SharedKeys.v10627, maskMove39), (EN.Certificate.SharedKeys.v12965, maskMove40), (EN.Certificate.SharedKeys.v13727, maskMove41), (EN.Certificate.SharedKeys.v10036, maskMove42), (EN.Certificate.SharedKeys.v13108, maskMove43), (EN.Certificate.SharedKeys.v13570, maskMove44), (EN.Certificate.SharedKeys.v13936, maskMove45), (EN.Certificate.SharedKeys.v11202, maskMove46), (EN.Certificate.SharedKeys.v13971, maskMove47), (EN.Certificate.SharedKeys.v14861, maskMove48), (EN.Certificate.SharedKeys.v15073, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2327391) 67108864, #[(⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02639, maskMove33), (EN.Certificate.SharedKeys.v05544, maskMove0), (EN.Certificate.SharedKeys.v07652, maskMove35), (EN.Certificate.SharedKeys.v07785, maskMove50), (EN.Certificate.SharedKeys.v10535, maskMove37), (EN.Certificate.SharedKeys.v09616, maskMove51), (EN.Certificate.SharedKeys.v10627, maskMove39), (EN.Certificate.SharedKeys.v12879, maskMove52), (EN.Certificate.SharedKeys.v13727, maskMove41), (EN.Certificate.SharedKeys.v09907, maskMove53), (EN.Certificate.SharedKeys.v13108, maskMove43), (EN.Certificate.SharedKeys.v11172, maskMove54), (EN.Certificate.SharedKeys.v13936, maskMove45), (EN.Certificate.SharedKeys.v13463, maskMove55), (EN.Certificate.SharedKeys.v13971, maskMove47), (EN.Certificate.SharedKeys.v14829, maskMove56), (EN.Certificate.SharedKeys.v15073, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-605467) 67108864, #[(⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02632, maskMove33), (EN.Certificate.SharedKeys.v06212, maskMove57), (EN.Certificate.SharedKeys.v09616, maskMove51), (EN.Certificate.SharedKeys.v07827, maskMove38), (EN.Certificate.SharedKeys.v10627, maskMove39), (EN.Certificate.SharedKeys.v12548, maskMove58), (EN.Certificate.SharedKeys.v12879, maskMove52), (EN.Certificate.SharedKeys.v12965, maskMove40), (EN.Certificate.SharedKeys.v13727, maskMove41), (EN.Certificate.SharedKeys.v10279, maskMove59), (EN.Certificate.SharedKeys.v13463, maskMove55), (EN.Certificate.SharedKeys.v11202, maskMove46), (EN.Certificate.SharedKeys.v13971, maskMove47), (EN.Certificate.SharedKeys.v14680, maskMove60), (EN.Certificate.SharedKeys.v14829, maskMove56), (EN.Certificate.SharedKeys.v14861, maskMove48), (EN.Certificate.SharedKeys.v15073, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1103785) 33554432, #[(⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02633, maskMove33), (EN.Certificate.SharedKeys.v06386, maskMove61), (EN.Certificate.SharedKeys.v07785, maskMove50), (EN.Certificate.SharedKeys.v09712, maskMove36), (EN.Certificate.SharedKeys.v10535, maskMove37), (EN.Certificate.SharedKeys.v12548, maskMove58), (EN.Certificate.SharedKeys.v12879, maskMove52), (EN.Certificate.SharedKeys.v12965, maskMove40), (EN.Certificate.SharedKeys.v13727, maskMove41), (EN.Certificate.SharedKeys.v10402, maskMove62), (EN.Certificate.SharedKeys.v11172, maskMove54), (EN.Certificate.SharedKeys.v13570, maskMove44), (EN.Certificate.SharedKeys.v13936, maskMove45), (EN.Certificate.SharedKeys.v14680, maskMove60), (EN.Certificate.SharedKeys.v14829, maskMove56), (EN.Certificate.SharedKeys.v14861, maskMove48), (EN.Certificate.SharedKeys.v15073, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-118873) 4194304, #[(⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02631, maskMove33), (EN.Certificate.SharedKeys.v08316, maskMove63), (EN.Certificate.SharedKeys.v09907, maskMove53), (EN.Certificate.SharedKeys.v10036, maskMove42), (EN.Certificate.SharedKeys.v13108, maskMove43), (EN.Certificate.SharedKeys.v10402, maskMove62), (EN.Certificate.SharedKeys.v11172, maskMove54), (EN.Certificate.SharedKeys.v13570, maskMove44), (EN.Certificate.SharedKeys.v13936, maskMove45), (EN.Certificate.SharedKeys.v10279, maskMove59), (EN.Certificate.SharedKeys.v13463, maskMove55), (EN.Certificate.SharedKeys.v11202, maskMove46), (EN.Certificate.SharedKeys.v13971, maskMove47), (EN.Certificate.SharedKeys.v14680, maskMove60), (EN.Certificate.SharedKeys.v14829, maskMove56), (EN.Certificate.SharedKeys.v14861, maskMove48), (EN.Certificate.SharedKeys.v15073, maskMove49)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (437899) 33554432, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05650, maskMove0), (EN.Certificate.SharedKeys.v16370, maskMove64), (EN.Certificate.SharedKeys.v17159, maskMove65), (EN.Certificate.SharedKeys.v17190, maskMove66), (EN.Certificate.SharedKeys.v18776, maskMove67), (EN.Certificate.SharedKeys.v18271, maskMove68), (EN.Certificate.SharedKeys.v19188, maskMove69), (EN.Certificate.SharedKeys.v22385, maskMove70), (EN.Certificate.SharedKeys.v23061, maskMove71), (EN.Certificate.SharedKeys.v18340, maskMove72), (EN.Certificate.SharedKeys.v22424, maskMove73), (EN.Certificate.SharedKeys.v19284, maskMove74), (EN.Certificate.SharedKeys.v23105, maskMove75), (EN.Certificate.SharedKeys.v25722, maskMove76), (EN.Certificate.SharedKeys.v26267, maskMove77), (EN.Certificate.SharedKeys.v26376, maskMove78), (EN.Certificate.SharedKeys.v27190, maskMove79), (EN.Certificate.SharedKeys.v24589, maskMove2), (EN.Certificate.SharedKeys.v24976, maskMove4), (EN.Certificate.SharedKeys.v25008, maskMove6), (EN.Certificate.SharedKeys.v27365, maskMove8), (EN.Certificate.SharedKeys.v27595, maskMove10), (EN.Certificate.SharedKeys.v27919, maskMove12), (EN.Certificate.SharedKeys.v28648, maskMove14), (EN.Certificate.SharedKeys.v29341, maskMove16), (EN.Certificate.SharedKeys.v27684, maskMove18), (EN.Certificate.SharedKeys.v28769, maskMove20), (EN.Certificate.SharedKeys.v28025, maskMove22), (EN.Certificate.SharedKeys.v29485, maskMove24), (EN.Certificate.SharedKeys.v29814, maskMove26), (EN.Certificate.SharedKeys.v29982, maskMove28), (EN.Certificate.SharedKeys.v30063, maskMove30), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2712059) 67108864, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05649, maskMove0), (EN.Certificate.SharedKeys.v16917, maskMove80), (EN.Certificate.SharedKeys.v17159, maskMove65), (EN.Certificate.SharedKeys.v18663, maskMove81), (EN.Certificate.SharedKeys.v18776, maskMove67), (EN.Certificate.SharedKeys.v19008, maskMove82), (EN.Certificate.SharedKeys.v19188, maskMove69), (EN.Certificate.SharedKeys.v22942, maskMove83), (EN.Certificate.SharedKeys.v23061, maskMove71), (EN.Certificate.SharedKeys.v22256, maskMove84), (EN.Certificate.SharedKeys.v22424, maskMove73), (EN.Certificate.SharedKeys.v22989, maskMove85), (EN.Certificate.SharedKeys.v23105, maskMove75), (EN.Certificate.SharedKeys.v26146, maskMove86), (EN.Certificate.SharedKeys.v26267, maskMove77), (EN.Certificate.SharedKeys.v27112, maskMove87), (EN.Certificate.SharedKeys.v27190, maskMove79), (EN.Certificate.SharedKeys.v24873, maskMove88), (EN.Certificate.SharedKeys.v24976, maskMove4), (EN.Certificate.SharedKeys.v27323, maskMove7), (EN.Certificate.SharedKeys.v27365, maskMove8), (EN.Certificate.SharedKeys.v27797, maskMove89), (EN.Certificate.SharedKeys.v27919, maskMove12), (EN.Certificate.SharedKeys.v29263, maskMove15), (EN.Certificate.SharedKeys.v29341, maskMove16), (EN.Certificate.SharedKeys.v28703, maskMove19), (EN.Certificate.SharedKeys.v28769, maskMove20), (EN.Certificate.SharedKeys.v29407, maskMove23), (EN.Certificate.SharedKeys.v29485, maskMove24), (EN.Certificate.SharedKeys.v29936, maskMove27), (EN.Certificate.SharedKeys.v29982, maskMove28), (EN.Certificate.SharedKeys.v30139, maskMove31), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1325953) 33554432, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05648, maskMove0), (EN.Certificate.SharedKeys.v16959, maskMove90), (EN.Certificate.SharedKeys.v17190, maskMove66), (EN.Certificate.SharedKeys.v18663, maskMove81), (EN.Certificate.SharedKeys.v18776, maskMove67), (EN.Certificate.SharedKeys.v22211, maskMove91), (EN.Certificate.SharedKeys.v22385, maskMove70), (EN.Certificate.SharedKeys.v22942, maskMove83), (EN.Certificate.SharedKeys.v23061, maskMove71), (EN.Certificate.SharedKeys.v19128, maskMove92), (EN.Certificate.SharedKeys.v19284, maskMove74), (EN.Certificate.SharedKeys.v22989, maskMove85), (EN.Certificate.SharedKeys.v23105, maskMove75), (EN.Certificate.SharedKeys.v26307, maskMove93), (EN.Certificate.SharedKeys.v26376, maskMove78), (EN.Certificate.SharedKeys.v27112, maskMove87), (EN.Certificate.SharedKeys.v27190, maskMove79), (EN.Certificate.SharedKeys.v24916, maskMove5), (EN.Certificate.SharedKeys.v25008, maskMove6), (EN.Certificate.SharedKeys.v27323, maskMove7), (EN.Certificate.SharedKeys.v27365, maskMove8), (EN.Certificate.SharedKeys.v28582, maskMove13), (EN.Certificate.SharedKeys.v28648, maskMove14), (EN.Certificate.SharedKeys.v29263, maskMove15), (EN.Certificate.SharedKeys.v29341, maskMove16), (EN.Certificate.SharedKeys.v27956, maskMove21), (EN.Certificate.SharedKeys.v28025, maskMove22), (EN.Certificate.SharedKeys.v29407, maskMove23), (EN.Certificate.SharedKeys.v29485, maskMove24), (EN.Certificate.SharedKeys.v30020, maskMove29), (EN.Certificate.SharedKeys.v30063, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove31), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-39133) 8388608, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05647, maskMove0), (EN.Certificate.SharedKeys.v18052, maskMove94), (EN.Certificate.SharedKeys.v18271, maskMove68), (EN.Certificate.SharedKeys.v19008, maskMove82), (EN.Certificate.SharedKeys.v19188, maskMove69), (EN.Certificate.SharedKeys.v22211, maskMove91), (EN.Certificate.SharedKeys.v22385, maskMove70), (EN.Certificate.SharedKeys.v22942, maskMove83), (EN.Certificate.SharedKeys.v23061, maskMove71), (EN.Certificate.SharedKeys.v25666, maskMove95), (EN.Certificate.SharedKeys.v25722, maskMove76), (EN.Certificate.SharedKeys.v26146, maskMove86), (EN.Certificate.SharedKeys.v26267, maskMove77), (EN.Certificate.SharedKeys.v26307, maskMove93), (EN.Certificate.SharedKeys.v26376, maskMove78), (EN.Certificate.SharedKeys.v27112, maskMove87), (EN.Certificate.SharedKeys.v27190, maskMove79), (EN.Certificate.SharedKeys.v27495, maskMove9), (EN.Certificate.SharedKeys.v27595, maskMove10), (EN.Certificate.SharedKeys.v27797, maskMove89), (EN.Certificate.SharedKeys.v27919, maskMove12), (EN.Certificate.SharedKeys.v28582, maskMove13), (EN.Certificate.SharedKeys.v28648, maskMove14), (EN.Certificate.SharedKeys.v29263, maskMove15), (EN.Certificate.SharedKeys.v29341, maskMove16), (EN.Certificate.SharedKeys.v29748, maskMove25), (EN.Certificate.SharedKeys.v29814, maskMove26), (EN.Certificate.SharedKeys.v29936, maskMove27), (EN.Certificate.SharedKeys.v29982, maskMove28), (EN.Certificate.SharedKeys.v30020, maskMove29), (EN.Certificate.SharedKeys.v30063, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove31), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1942515) 33554432, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05646, maskMove0), (EN.Certificate.SharedKeys.v18116, maskMove96), (EN.Certificate.SharedKeys.v18340, maskMove72), (EN.Certificate.SharedKeys.v22256, maskMove84), (EN.Certificate.SharedKeys.v22424, maskMove73), (EN.Certificate.SharedKeys.v19128, maskMove92), (EN.Certificate.SharedKeys.v19284, maskMove74), (EN.Certificate.SharedKeys.v22989, maskMove85), (EN.Certificate.SharedKeys.v23105, maskMove75), (EN.Certificate.SharedKeys.v25666, maskMove95), (EN.Certificate.SharedKeys.v25722, maskMove76), (EN.Certificate.SharedKeys.v26146, maskMove86), (EN.Certificate.SharedKeys.v26267, maskMove77), (EN.Certificate.SharedKeys.v26307, maskMove93), (EN.Certificate.SharedKeys.v26376, maskMove78), (EN.Certificate.SharedKeys.v27112, maskMove87), (EN.Certificate.SharedKeys.v27190, maskMove79), (EN.Certificate.SharedKeys.v27626, maskMove17), (EN.Certificate.SharedKeys.v27684, maskMove18), (EN.Certificate.SharedKeys.v28703, maskMove19), (EN.Certificate.SharedKeys.v28769, maskMove20), (EN.Certificate.SharedKeys.v27956, maskMove21), (EN.Certificate.SharedKeys.v28025, maskMove22), (EN.Certificate.SharedKeys.v29407, maskMove23), (EN.Certificate.SharedKeys.v29485, maskMove24), (EN.Certificate.SharedKeys.v29748, maskMove25), (EN.Certificate.SharedKeys.v29814, maskMove26), (EN.Certificate.SharedKeys.v29936, maskMove27), (EN.Certificate.SharedKeys.v29982, maskMove28), (EN.Certificate.SharedKeys.v30020, maskMove29), (EN.Certificate.SharedKeys.v30063, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove31), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-960393) 33554432, #[(⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05645, maskMove0), (EN.Certificate.SharedKeys.v24506, maskMove1), (EN.Certificate.SharedKeys.v24589, maskMove2), (EN.Certificate.SharedKeys.v24873, maskMove88), (EN.Certificate.SharedKeys.v24976, maskMove4), (EN.Certificate.SharedKeys.v24916, maskMove5), (EN.Certificate.SharedKeys.v25008, maskMove6), (EN.Certificate.SharedKeys.v27323, maskMove7), (EN.Certificate.SharedKeys.v27365, maskMove8), (EN.Certificate.SharedKeys.v27495, maskMove9), (EN.Certificate.SharedKeys.v27595, maskMove10), (EN.Certificate.SharedKeys.v27797, maskMove89), (EN.Certificate.SharedKeys.v27919, maskMove12), (EN.Certificate.SharedKeys.v28582, maskMove13), (EN.Certificate.SharedKeys.v28648, maskMove14), (EN.Certificate.SharedKeys.v29263, maskMove15), (EN.Certificate.SharedKeys.v29341, maskMove16), (EN.Certificate.SharedKeys.v27626, maskMove17), (EN.Certificate.SharedKeys.v27684, maskMove18), (EN.Certificate.SharedKeys.v28703, maskMove19), (EN.Certificate.SharedKeys.v28769, maskMove20), (EN.Certificate.SharedKeys.v27956, maskMove21), (EN.Certificate.SharedKeys.v28025, maskMove22), (EN.Certificate.SharedKeys.v29407, maskMove23), (EN.Certificate.SharedKeys.v29485, maskMove24), (EN.Certificate.SharedKeys.v29748, maskMove25), (EN.Certificate.SharedKeys.v29814, maskMove26), (EN.Certificate.SharedKeys.v29936, maskMove27), (EN.Certificate.SharedKeys.v29982, maskMove28), (EN.Certificate.SharedKeys.v30020, maskMove29), (EN.Certificate.SharedKeys.v30063, maskMove30), (EN.Certificate.SharedKeys.v30139, maskMove31), (EN.Certificate.SharedKeys.v30230, maskMove32)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-92169) 33554432, #[(⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02655, maskMove33), (EN.Certificate.SharedKeys.v05657, maskMove34), (EN.Certificate.SharedKeys.v07659, maskMove35), (EN.Certificate.SharedKeys.v09719, maskMove36), (EN.Certificate.SharedKeys.v10542, maskMove37), (EN.Certificate.SharedKeys.v07840, maskMove38), (EN.Certificate.SharedKeys.v10641, maskMove39), (EN.Certificate.SharedKeys.v12971, maskMove40), (EN.Certificate.SharedKeys.v13734, maskMove41), (EN.Certificate.SharedKeys.v10001, maskMove42), (EN.Certificate.SharedKeys.v13072, maskMove43), (EN.Certificate.SharedKeys.v13530, maskMove44), (EN.Certificate.SharedKeys.v13904, maskMove45), (EN.Certificate.SharedKeys.v11222, maskMove46), (EN.Certificate.SharedKeys.v13998, maskMove47), (EN.Certificate.SharedKeys.v14867, maskMove48), (EN.Certificate.SharedKeys.v15080, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-23475) 8388608, #[(⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02660, maskMove33), (EN.Certificate.SharedKeys.v05551, maskMove0), (EN.Certificate.SharedKeys.v07659, maskMove35), (EN.Certificate.SharedKeys.v07759, maskMove50), (EN.Certificate.SharedKeys.v10542, maskMove37), (EN.Certificate.SharedKeys.v09628, maskMove51), (EN.Certificate.SharedKeys.v10641, maskMove39), (EN.Certificate.SharedKeys.v12892, maskMove52), (EN.Certificate.SharedKeys.v13734, maskMove41), (EN.Certificate.SharedKeys.v09816, maskMove53), (EN.Certificate.SharedKeys.v13072, maskMove43), (EN.Certificate.SharedKeys.v11091, maskMove54), (EN.Certificate.SharedKeys.v13904, maskMove45), (EN.Certificate.SharedKeys.v13503, maskMove55), (EN.Certificate.SharedKeys.v13998, maskMove47), (EN.Certificate.SharedKeys.v14790, maskMove56), (EN.Certificate.SharedKeys.v15080, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-511419) 67108864, #[(⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02653, maskMove33), (EN.Certificate.SharedKeys.v06254, maskMove57), (EN.Certificate.SharedKeys.v09628, maskMove51), (EN.Certificate.SharedKeys.v07840, maskMove38), (EN.Certificate.SharedKeys.v10641, maskMove39), (EN.Certificate.SharedKeys.v12554, maskMove97), (EN.Certificate.SharedKeys.v12892, maskMove52), (EN.Certificate.SharedKeys.v12971, maskMove40), (EN.Certificate.SharedKeys.v13734, maskMove41), (EN.Certificate.SharedKeys.v10297, maskMove59), (EN.Certificate.SharedKeys.v13503, maskMove55), (EN.Certificate.SharedKeys.v11222, maskMove46), (EN.Certificate.SharedKeys.v13998, maskMove47), (EN.Certificate.SharedKeys.v14661, maskMove60), (EN.Certificate.SharedKeys.v14790, maskMove56), (EN.Certificate.SharedKeys.v14867, maskMove48), (EN.Certificate.SharedKeys.v15080, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-448283) 67108864, #[(⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02654, maskMove33), (EN.Certificate.SharedKeys.v06372, maskMove61), (EN.Certificate.SharedKeys.v07759, maskMove50), (EN.Certificate.SharedKeys.v09719, maskMove36), (EN.Certificate.SharedKeys.v10542, maskMove37), (EN.Certificate.SharedKeys.v12554, maskMove97), (EN.Certificate.SharedKeys.v12892, maskMove52), (EN.Certificate.SharedKeys.v12971, maskMove40), (EN.Certificate.SharedKeys.v13734, maskMove41), (EN.Certificate.SharedKeys.v10369, maskMove62), (EN.Certificate.SharedKeys.v11091, maskMove54), (EN.Certificate.SharedKeys.v13530, maskMove44), (EN.Certificate.SharedKeys.v13904, maskMove45), (EN.Certificate.SharedKeys.v14661, maskMove60), (EN.Certificate.SharedKeys.v14790, maskMove56), (EN.Certificate.SharedKeys.v14867, maskMove48), (EN.Certificate.SharedKeys.v15080, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06000
end
