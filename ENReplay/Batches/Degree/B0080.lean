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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P014
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-19547125) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00432, maskMove0), (EN.Certificate.SharedKeys.v01223, maskMove1), (EN.Certificate.SharedKeys.v01642, maskMove2), (EN.Certificate.SharedKeys.v02171, maskMove3), (EN.Certificate.SharedKeys.v02378, maskMove4), (EN.Certificate.SharedKeys.v02676, maskMove5), (EN.Certificate.SharedKeys.v02980, maskMove6), (EN.Certificate.SharedKeys.v03249, maskMove7), (EN.Certificate.SharedKeys.v03495, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (2338553) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00427, maskMove0), (EN.Certificate.SharedKeys.v01888, maskMove9), (EN.Certificate.SharedKeys.v02480, maskMove10), (EN.Certificate.SharedKeys.v02676, maskMove5), (EN.Certificate.SharedKeys.v02980, maskMove6), (EN.Certificate.SharedKeys.v02685, maskMove11), (EN.Certificate.SharedKeys.v02989, maskMove12), (EN.Certificate.SharedKeys.v03249, maskMove7), (EN.Certificate.SharedKeys.v03495, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2017121) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01228, maskMove13), (EN.Certificate.SharedKeys.v04039, maskMove14), (EN.Certificate.SharedKeys.v04302, maskMove15), (EN.Certificate.SharedKeys.v05348, maskMove16), (EN.Certificate.SharedKeys.v05935, maskMove17), (EN.Certificate.SharedKeys.v06119, maskMove18), (EN.Certificate.SharedKeys.v06530, maskMove19), (EN.Certificate.SharedKeys.v08741, maskMove20), (EN.Certificate.SharedKeys.v08996, maskMove21), (EN.Certificate.SharedKeys.v05634, maskMove22), (EN.Certificate.SharedKeys.v06574, maskMove23), (EN.Certificate.SharedKeys.v08426, maskMove24), (EN.Certificate.SharedKeys.v09016, maskMove25), (EN.Certificate.SharedKeys.v09688, maskMove26), (EN.Certificate.SharedKeys.v10267, maskMove27), (EN.Certificate.SharedKeys.v10693, maskMove28), (EN.Certificate.SharedKeys.v10911, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-148115) 33554432, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01219, maskMove13), (EN.Certificate.SharedKeys.v05169, maskMove30), (EN.Certificate.SharedKeys.v06153, maskMove31), (EN.Certificate.SharedKeys.v05634, maskMove22), (EN.Certificate.SharedKeys.v06574, maskMove23), (EN.Certificate.SharedKeys.v08281, maskMove32), (EN.Certificate.SharedKeys.v08777, maskMove33), (EN.Certificate.SharedKeys.v08426, maskMove24), (EN.Certificate.SharedKeys.v09016, maskMove25), (EN.Certificate.SharedKeys.v09556, maskMove34), (EN.Certificate.SharedKeys.v09693, maskMove35), (EN.Certificate.SharedKeys.v09688, maskMove26), (EN.Certificate.SharedKeys.v10267, maskMove27), (EN.Certificate.SharedKeys.v10393, maskMove36), (EN.Certificate.SharedKeys.v10678, maskMove37), (EN.Certificate.SharedKeys.v10693, maskMove28), (EN.Certificate.SharedKeys.v10911, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1945529) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01233, maskMove13), (EN.Certificate.SharedKeys.v04018, maskMove38), (EN.Certificate.SharedKeys.v04302, maskMove15), (EN.Certificate.SharedKeys.v05291, maskMove39), (EN.Certificate.SharedKeys.v05935, maskMove17), (EN.Certificate.SharedKeys.v05596, maskMove40), (EN.Certificate.SharedKeys.v06530, maskMove19), (EN.Certificate.SharedKeys.v08412, maskMove41), (EN.Certificate.SharedKeys.v08996, maskMove21), (EN.Certificate.SharedKeys.v06153, maskMove31), (EN.Certificate.SharedKeys.v06574, maskMove23), (EN.Certificate.SharedKeys.v08777, maskMove33), (EN.Certificate.SharedKeys.v09016, maskMove25), (EN.Certificate.SharedKeys.v09693, maskMove35), (EN.Certificate.SharedKeys.v10267, maskMove27), (EN.Certificate.SharedKeys.v10678, maskMove37), (EN.Certificate.SharedKeys.v10911, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1035719) 33554432, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01224, maskMove13), (EN.Certificate.SharedKeys.v04922, maskMove42), (EN.Certificate.SharedKeys.v05291, maskMove39), (EN.Certificate.SharedKeys.v05348, maskMove16), (EN.Certificate.SharedKeys.v05935, maskMove17), (EN.Certificate.SharedKeys.v08261, maskMove43), (EN.Certificate.SharedKeys.v08412, maskMove41), (EN.Certificate.SharedKeys.v08741, maskMove20), (EN.Certificate.SharedKeys.v08996, maskMove21), (EN.Certificate.SharedKeys.v08281, maskMove32), (EN.Certificate.SharedKeys.v08777, maskMove33), (EN.Certificate.SharedKeys.v08426, maskMove24), (EN.Certificate.SharedKeys.v09016, maskMove25), (EN.Certificate.SharedKeys.v10393, maskMove36), (EN.Certificate.SharedKeys.v10678, maskMove37), (EN.Certificate.SharedKeys.v10693, maskMove28), (EN.Certificate.SharedKeys.v10911, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1754443) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01221, maskMove13), (EN.Certificate.SharedKeys.v05123, maskMove44), (EN.Certificate.SharedKeys.v05596, maskMove40), (EN.Certificate.SharedKeys.v06119, maskMove18), (EN.Certificate.SharedKeys.v06530, maskMove19), (EN.Certificate.SharedKeys.v08261, maskMove43), (EN.Certificate.SharedKeys.v08412, maskMove41), (EN.Certificate.SharedKeys.v08741, maskMove20), (EN.Certificate.SharedKeys.v08996, maskMove21), (EN.Certificate.SharedKeys.v09556, maskMove34), (EN.Certificate.SharedKeys.v09693, maskMove35), (EN.Certificate.SharedKeys.v09688, maskMove26), (EN.Certificate.SharedKeys.v10267, maskMove27), (EN.Certificate.SharedKeys.v10393, maskMove36), (EN.Certificate.SharedKeys.v10678, maskMove37), (EN.Certificate.SharedKeys.v10693, maskMove28), (EN.Certificate.SharedKeys.v10911, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3060325) 67108864, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05170, maskMove45), (EN.Certificate.SharedKeys.v16297, maskMove46), (EN.Certificate.SharedKeys.v16958, maskMove47), (EN.Certificate.SharedKeys.v17047, maskMove48), (EN.Certificate.SharedKeys.v18541, maskMove49), (EN.Certificate.SharedKeys.v18143, maskMove50), (EN.Certificate.SharedKeys.v18876, maskMove51), (EN.Certificate.SharedKeys.v21976, maskMove52), (EN.Certificate.SharedKeys.v22598, maskMove53), (EN.Certificate.SharedKeys.v18239, maskMove54), (EN.Certificate.SharedKeys.v22207, maskMove55), (EN.Certificate.SharedKeys.v19080, maskMove56), (EN.Certificate.SharedKeys.v22784, maskMove57), (EN.Certificate.SharedKeys.v25683, maskMove58), (EN.Certificate.SharedKeys.v25898, maskMove59), (EN.Certificate.SharedKeys.v26046, maskMove60), (EN.Certificate.SharedKeys.v26810, maskMove61), (EN.Certificate.SharedKeys.v24167, maskMove62), (EN.Certificate.SharedKeys.v24233, maskMove63), (EN.Certificate.SharedKeys.v24732, maskMove64), (EN.Certificate.SharedKeys.v26453, maskMove65), (EN.Certificate.SharedKeys.v26535, maskMove66), (EN.Certificate.SharedKeys.v26645, maskMove67), (EN.Certificate.SharedKeys.v28128, maskMove68), (EN.Certificate.SharedKeys.v28249, maskMove69), (EN.Certificate.SharedKeys.v27431, maskMove70), (EN.Certificate.SharedKeys.v28306, maskMove71), (EN.Certificate.SharedKeys.v27740, maskMove72), (EN.Certificate.SharedKeys.v28426, maskMove73), (EN.Certificate.SharedKeys.v28526, maskMove74), (EN.Certificate.SharedKeys.v28647, maskMove75), (EN.Certificate.SharedKeys.v28768, maskMove76), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3134003) 67108864, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05169, maskMove45), (EN.Certificate.SharedKeys.v16435, maskMove78), (EN.Certificate.SharedKeys.v16958, maskMove47), (EN.Certificate.SharedKeys.v18403, maskMove79), (EN.Certificate.SharedKeys.v18541, maskMove49), (EN.Certificate.SharedKeys.v18462, maskMove80), (EN.Certificate.SharedKeys.v18876, maskMove51), (EN.Certificate.SharedKeys.v22541, maskMove81), (EN.Certificate.SharedKeys.v22598, maskMove53), (EN.Certificate.SharedKeys.v22065, maskMove82), (EN.Certificate.SharedKeys.v22207, maskMove55), (EN.Certificate.SharedKeys.v22693, maskMove83), (EN.Certificate.SharedKeys.v22784, maskMove57), (EN.Certificate.SharedKeys.v25851, maskMove84), (EN.Certificate.SharedKeys.v25898, maskMove59), (EN.Certificate.SharedKeys.v26744, maskMove85), (EN.Certificate.SharedKeys.v26810, maskMove61), (EN.Certificate.SharedKeys.v22170, maskMove86), (EN.Certificate.SharedKeys.v24233, maskMove63), (EN.Certificate.SharedKeys.v25771, maskMove87), (EN.Certificate.SharedKeys.v26453, maskMove65), (EN.Certificate.SharedKeys.v26094, maskMove88), (EN.Certificate.SharedKeys.v26645, maskMove67), (EN.Certificate.SharedKeys.v28183, maskMove89), (EN.Certificate.SharedKeys.v28249, maskMove69), (EN.Certificate.SharedKeys.v28275, maskMove90), (EN.Certificate.SharedKeys.v28306, maskMove71), (EN.Certificate.SharedKeys.v28360, maskMove91), (EN.Certificate.SharedKeys.v28426, maskMove73), (EN.Certificate.SharedKeys.v28581, maskMove92), (EN.Certificate.SharedKeys.v28647, maskMove75), (EN.Certificate.SharedKeys.v28834, maskMove93), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1955745) 67108864, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05168, maskMove45), (EN.Certificate.SharedKeys.v16710, maskMove94), (EN.Certificate.SharedKeys.v17047, maskMove48), (EN.Certificate.SharedKeys.v18403, maskMove79), (EN.Certificate.SharedKeys.v18541, maskMove49), (EN.Certificate.SharedKeys.v21840, maskMove95), (EN.Certificate.SharedKeys.v21976, maskMove52), (EN.Certificate.SharedKeys.v22541, maskMove81), (EN.Certificate.SharedKeys.v22598, maskMove53), (EN.Certificate.SharedKeys.v18951, maskMove96), (EN.Certificate.SharedKeys.v19080, maskMove56), (EN.Certificate.SharedKeys.v22693, maskMove83), (EN.Certificate.SharedKeys.v22784, maskMove57), (EN.Certificate.SharedKeys.v26002, maskMove97), (EN.Certificate.SharedKeys.v26046, maskMove60), (EN.Certificate.SharedKeys.v26744, maskMove85), (EN.Certificate.SharedKeys.v26810, maskMove61), (EN.Certificate.SharedKeys.v24502, maskMove98), (EN.Certificate.SharedKeys.v24732, maskMove64), (EN.Certificate.SharedKeys.v25771, maskMove87), (EN.Certificate.SharedKeys.v26453, maskMove65), (EN.Certificate.SharedKeys.v28094, maskMove99), (EN.Certificate.SharedKeys.v28128, maskMove68), (EN.Certificate.SharedKeys.v28183, maskMove89), (EN.Certificate.SharedKeys.v28249, maskMove69), (EN.Certificate.SharedKeys.v27490, maskMove100), (EN.Certificate.SharedKeys.v27740, maskMove72), (EN.Certificate.SharedKeys.v28360, maskMove91), (EN.Certificate.SharedKeys.v28426, maskMove73), (EN.Certificate.SharedKeys.v28702, maskMove101), (EN.Certificate.SharedKeys.v28768, maskMove76), (EN.Certificate.SharedKeys.v28834, maskMove93), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (2163745) 33554432, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05167, maskMove45), (EN.Certificate.SharedKeys.v17932, maskMove102), (EN.Certificate.SharedKeys.v18143, maskMove50), (EN.Certificate.SharedKeys.v18462, maskMove80), (EN.Certificate.SharedKeys.v18876, maskMove51), (EN.Certificate.SharedKeys.v21840, maskMove95), (EN.Certificate.SharedKeys.v21976, maskMove52), (EN.Certificate.SharedKeys.v22541, maskMove81), (EN.Certificate.SharedKeys.v22598, maskMove53), (EN.Certificate.SharedKeys.v25630, maskMove103), (EN.Certificate.SharedKeys.v25683, maskMove58), (EN.Certificate.SharedKeys.v25851, maskMove84), (EN.Certificate.SharedKeys.v25898, maskMove59), (EN.Certificate.SharedKeys.v26002, maskMove97), (EN.Certificate.SharedKeys.v26046, maskMove60), (EN.Certificate.SharedKeys.v26744, maskMove85), (EN.Certificate.SharedKeys.v26810, maskMove61), (EN.Certificate.SharedKeys.v25976, maskMove104), (EN.Certificate.SharedKeys.v26535, maskMove66), (EN.Certificate.SharedKeys.v26094, maskMove88), (EN.Certificate.SharedKeys.v26645, maskMove67), (EN.Certificate.SharedKeys.v28094, maskMove99), (EN.Certificate.SharedKeys.v28128, maskMove68), (EN.Certificate.SharedKeys.v28183, maskMove89), (EN.Certificate.SharedKeys.v28249, maskMove69), (EN.Certificate.SharedKeys.v28471, maskMove105), (EN.Certificate.SharedKeys.v28526, maskMove74), (EN.Certificate.SharedKeys.v28581, maskMove92), (EN.Certificate.SharedKeys.v28647, maskMove75), (EN.Certificate.SharedKeys.v28702, maskMove101), (EN.Certificate.SharedKeys.v28768, maskMove76), (EN.Certificate.SharedKeys.v28834, maskMove93), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1558899) 33554432, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05166, maskMove45), (EN.Certificate.SharedKeys.v18008, maskMove106), (EN.Certificate.SharedKeys.v18239, maskMove54), (EN.Certificate.SharedKeys.v22065, maskMove82), (EN.Certificate.SharedKeys.v22207, maskMove55), (EN.Certificate.SharedKeys.v18951, maskMove96), (EN.Certificate.SharedKeys.v19080, maskMove56), (EN.Certificate.SharedKeys.v22693, maskMove83), (EN.Certificate.SharedKeys.v22784, maskMove57), (EN.Certificate.SharedKeys.v25630, maskMove103), (EN.Certificate.SharedKeys.v25683, maskMove58), (EN.Certificate.SharedKeys.v25851, maskMove84), (EN.Certificate.SharedKeys.v25898, maskMove59), (EN.Certificate.SharedKeys.v26002, maskMove97), (EN.Certificate.SharedKeys.v26046, maskMove60), (EN.Certificate.SharedKeys.v26744, maskMove85), (EN.Certificate.SharedKeys.v26810, maskMove61), (EN.Certificate.SharedKeys.v27406, maskMove107), (EN.Certificate.SharedKeys.v27431, maskMove70), (EN.Certificate.SharedKeys.v28275, maskMove90), (EN.Certificate.SharedKeys.v28306, maskMove71), (EN.Certificate.SharedKeys.v27490, maskMove100), (EN.Certificate.SharedKeys.v27740, maskMove72), (EN.Certificate.SharedKeys.v28360, maskMove91), (EN.Certificate.SharedKeys.v28426, maskMove73), (EN.Certificate.SharedKeys.v28471, maskMove105), (EN.Certificate.SharedKeys.v28526, maskMove74), (EN.Certificate.SharedKeys.v28581, maskMove92), (EN.Certificate.SharedKeys.v28647, maskMove75), (EN.Certificate.SharedKeys.v28702, maskMove101), (EN.Certificate.SharedKeys.v28768, maskMove76), (EN.Certificate.SharedKeys.v28834, maskMove93), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-814211) 16777216, #[(⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05165, maskMove45), (EN.Certificate.SharedKeys.v21790, maskMove108), (EN.Certificate.SharedKeys.v24167, maskMove62), (EN.Certificate.SharedKeys.v22170, maskMove86), (EN.Certificate.SharedKeys.v24233, maskMove63), (EN.Certificate.SharedKeys.v24502, maskMove98), (EN.Certificate.SharedKeys.v24732, maskMove64), (EN.Certificate.SharedKeys.v25771, maskMove87), (EN.Certificate.SharedKeys.v26453, maskMove65), (EN.Certificate.SharedKeys.v25976, maskMove104), (EN.Certificate.SharedKeys.v26535, maskMove66), (EN.Certificate.SharedKeys.v26094, maskMove88), (EN.Certificate.SharedKeys.v26645, maskMove67), (EN.Certificate.SharedKeys.v28094, maskMove99), (EN.Certificate.SharedKeys.v28128, maskMove68), (EN.Certificate.SharedKeys.v28183, maskMove89), (EN.Certificate.SharedKeys.v28249, maskMove69), (EN.Certificate.SharedKeys.v27406, maskMove107), (EN.Certificate.SharedKeys.v27431, maskMove70), (EN.Certificate.SharedKeys.v28275, maskMove90), (EN.Certificate.SharedKeys.v28306, maskMove71), (EN.Certificate.SharedKeys.v27490, maskMove100), (EN.Certificate.SharedKeys.v27740, maskMove72), (EN.Certificate.SharedKeys.v28360, maskMove91), (EN.Certificate.SharedKeys.v28426, maskMove73), (EN.Certificate.SharedKeys.v28471, maskMove105), (EN.Certificate.SharedKeys.v28526, maskMove74), (EN.Certificate.SharedKeys.v28581, maskMove92), (EN.Certificate.SharedKeys.v28647, maskMove75), (EN.Certificate.SharedKeys.v28702, maskMove101), (EN.Certificate.SharedKeys.v28768, maskMove76), (EN.Certificate.SharedKeys.v28834, maskMove93), (EN.Certificate.SharedKeys.v28912, maskMove77)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1851795) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00406, maskMove0), (EN.Certificate.SharedKeys.v01249, maskMove109), (EN.Certificate.SharedKeys.v01628, maskMove110), (EN.Certificate.SharedKeys.v02156, maskMove3), (EN.Certificate.SharedKeys.v02365, maskMove111), (EN.Certificate.SharedKeys.v02632, maskMove11), (EN.Certificate.SharedKeys.v02936, maskMove12), (EN.Certificate.SharedKeys.v03222, maskMove7), (EN.Certificate.SharedKeys.v03468, maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-299917) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00404, maskMove0), (EN.Certificate.SharedKeys.v01845, maskMove9), (EN.Certificate.SharedKeys.v02429, maskMove10), (EN.Certificate.SharedKeys.v02624, maskMove5), (EN.Certificate.SharedKeys.v02928, maskMove6), (EN.Certificate.SharedKeys.v02632, maskMove11), (EN.Certificate.SharedKeys.v02936, maskMove12), (EN.Certificate.SharedKeys.v03222, maskMove7), (EN.Certificate.SharedKeys.v03468, maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2095757) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00415, maskMove0), (EN.Certificate.SharedKeys.v00949, maskMove112), (EN.Certificate.SharedKeys.v01624, maskMove113), (EN.Certificate.SharedKeys.v01628, maskMove110), (EN.Certificate.SharedKeys.v02365, maskMove111), (EN.Certificate.SharedKeys.v02429, maskMove10), (EN.Certificate.SharedKeys.v02928, maskMove6), (EN.Certificate.SharedKeys.v02936, maskMove12), (EN.Certificate.SharedKeys.v03468, maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-97873) 2097152, #[(⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00409, maskMove0), (EN.Certificate.SharedKeys.v01245, maskMove1), (EN.Certificate.SharedKeys.v01624, maskMove2), (EN.Certificate.SharedKeys.v02156, maskMove3), (EN.Certificate.SharedKeys.v02365, maskMove4), (EN.Certificate.SharedKeys.v02624, maskMove5), (EN.Certificate.SharedKeys.v02928, maskMove6), (EN.Certificate.SharedKeys.v03222, maskMove7), (EN.Certificate.SharedKeys.v03468, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-78963) 33554432, #[(⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01837, maskMove9), (EN.Certificate.SharedKeys.v05177, maskMove10), (EN.Certificate.SharedKeys.v06212, maskMove11), (EN.Certificate.SharedKeys.v07133, maskMove12), (EN.Certificate.SharedKeys.v08660, maskMove13), (EN.Certificate.SharedKeys.v08542, maskMove14), (EN.Certificate.SharedKeys.v09092, maskMove15), (EN.Certificate.SharedKeys.v11945, maskMove16), (EN.Certificate.SharedKeys.v12021, maskMove17), (EN.Certificate.SharedKeys.v09539, maskMove18), (EN.Certificate.SharedKeys.v12548, maskMove19), (EN.Certificate.SharedKeys.v09909, maskMove20), (EN.Certificate.SharedKeys.v12676, maskMove21), (EN.Certificate.SharedKeys.v12798, maskMove22), (EN.Certificate.SharedKeys.v12962, maskMove23), (EN.Certificate.SharedKeys.v13107, maskMove24), (EN.Certificate.SharedKeys.v13321, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (463907) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01845, maskMove9), (EN.Certificate.SharedKeys.v04494, maskMove26), (EN.Certificate.SharedKeys.v06072, maskMove27), (EN.Certificate.SharedKeys.v06210, maskMove28), (EN.Certificate.SharedKeys.v08658, maskMove29), (EN.Certificate.SharedKeys.v06212, maskMove11), (EN.Certificate.SharedKeys.v08660, maskMove13), (EN.Certificate.SharedKeys.v09092, maskMove15), (EN.Certificate.SharedKeys.v12021, maskMove17), (EN.Certificate.SharedKeys.v12320, maskMove30), (EN.Certificate.SharedKeys.v12373, maskMove31), (EN.Certificate.SharedKeys.v12546, maskMove32), (EN.Certificate.SharedKeys.v12672, maskMove33), (EN.Certificate.SharedKeys.v12548, maskMove19), (EN.Certificate.SharedKeys.v12676, maskMove21), (EN.Certificate.SharedKeys.v12962, maskMove23), (EN.Certificate.SharedKeys.v13321, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (573563) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01841, maskMove9), (EN.Certificate.SharedKeys.v04754, maskMove34), (EN.Certificate.SharedKeys.v06072, maskMove27), (EN.Certificate.SharedKeys.v07130, maskMove35), (EN.Certificate.SharedKeys.v08658, maskMove29), (EN.Certificate.SharedKeys.v07133, maskMove12), (EN.Certificate.SharedKeys.v08660, maskMove13), (EN.Certificate.SharedKeys.v11945, maskMove16), (EN.Certificate.SharedKeys.v12021, maskMove17), (EN.Certificate.SharedKeys.v07249, maskMove36), (EN.Certificate.SharedKeys.v12373, maskMove31), (EN.Certificate.SharedKeys.v09905, maskMove37), (EN.Certificate.SharedKeys.v12672, maskMove33), (EN.Certificate.SharedKeys.v09909, maskMove20), (EN.Certificate.SharedKeys.v12676, maskMove21), (EN.Certificate.SharedKeys.v13107, maskMove24), (EN.Certificate.SharedKeys.v13321, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-279391) 8388608, #[(⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01838, maskMove9), (EN.Certificate.SharedKeys.v05174, maskMove38), (EN.Certificate.SharedKeys.v06210, maskMove28), (EN.Certificate.SharedKeys.v07130, maskMove35), (EN.Certificate.SharedKeys.v08658, maskMove29), (EN.Certificate.SharedKeys.v08542, maskMove14), (EN.Certificate.SharedKeys.v09092, maskMove15), (EN.Certificate.SharedKeys.v11945, maskMove16), (EN.Certificate.SharedKeys.v12021, maskMove17), (EN.Certificate.SharedKeys.v09535, maskMove39), (EN.Certificate.SharedKeys.v12546, maskMove32), (EN.Certificate.SharedKeys.v09905, maskMove37), (EN.Certificate.SharedKeys.v12672, maskMove33), (EN.Certificate.SharedKeys.v12798, maskMove22), (EN.Certificate.SharedKeys.v12962, maskMove23), (EN.Certificate.SharedKeys.v13107, maskMove24), (EN.Certificate.SharedKeys.v13321, maskMove25)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (357393) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01836, maskMove9), (EN.Certificate.SharedKeys.v06054, maskMove40), (EN.Certificate.SharedKeys.v12320, maskMove30), (EN.Certificate.SharedKeys.v07249, maskMove36), (EN.Certificate.SharedKeys.v12373, maskMove31), (EN.Certificate.SharedKeys.v09535, maskMove39), (EN.Certificate.SharedKeys.v12546, maskMove32), (EN.Certificate.SharedKeys.v09905, maskMove37), (EN.Certificate.SharedKeys.v12672, maskMove33), (EN.Certificate.SharedKeys.v09539, maskMove18), (EN.Certificate.SharedKeys.v12548, maskMove19), (EN.Certificate.SharedKeys.v09909, maskMove20), (EN.Certificate.SharedKeys.v12676, maskMove21), (EN.Certificate.SharedKeys.v12798, maskMove22), (EN.Certificate.SharedKeys.v12962, maskMove23), (EN.Certificate.SharedKeys.v13107, maskMove24), (EN.Certificate.SharedKeys.v13321, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (676213) 33554432, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01249, maskMove41), (EN.Certificate.SharedKeys.v04064, maskMove42), (EN.Certificate.SharedKeys.v04309, maskMove43), (EN.Certificate.SharedKeys.v05390, maskMove44), (EN.Certificate.SharedKeys.v05949, maskMove45), (EN.Certificate.SharedKeys.v06138, maskMove46), (EN.Certificate.SharedKeys.v06551, maskMove47), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v09003, maskMove49), (EN.Certificate.SharedKeys.v05648, maskMove50), (EN.Certificate.SharedKeys.v06616, maskMove51), (EN.Certificate.SharedKeys.v08467, maskMove52), (EN.Certificate.SharedKeys.v09077, maskMove53), (EN.Certificate.SharedKeys.v09709, maskMove54), (EN.Certificate.SharedKeys.v10249, maskMove55), (EN.Certificate.SharedKeys.v10721, maskMove56), (EN.Certificate.SharedKeys.v10918, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (561223) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01240, maskMove41), (EN.Certificate.SharedKeys.v05176, maskMove58), (EN.Certificate.SharedKeys.v06166, maskMove59), (EN.Certificate.SharedKeys.v05648, maskMove50), (EN.Certificate.SharedKeys.v06616, maskMove51), (EN.Certificate.SharedKeys.v08315, maskMove60), (EN.Certificate.SharedKeys.v08868, maskMove61), (EN.Certificate.SharedKeys.v08467, maskMove52), (EN.Certificate.SharedKeys.v09077, maskMove53), (EN.Certificate.SharedKeys.v09536, maskMove62), (EN.Certificate.SharedKeys.v09668, maskMove63), (EN.Certificate.SharedKeys.v09709, maskMove54), (EN.Certificate.SharedKeys.v10249, maskMove55), (EN.Certificate.SharedKeys.v10400, maskMove64), (EN.Certificate.SharedKeys.v10685, maskMove65), (EN.Certificate.SharedKeys.v10721, maskMove56), (EN.Certificate.SharedKeys.v10918, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (9993) 524288, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01254, maskMove41), (EN.Certificate.SharedKeys.v04025, maskMove66), (EN.Certificate.SharedKeys.v04309, maskMove43), (EN.Certificate.SharedKeys.v05340, maskMove67), (EN.Certificate.SharedKeys.v05949, maskMove45), (EN.Certificate.SharedKeys.v05617, maskMove68), (EN.Certificate.SharedKeys.v06551, maskMove47), (EN.Certificate.SharedKeys.v08419, maskMove69), (EN.Certificate.SharedKeys.v09003, maskMove49), (EN.Certificate.SharedKeys.v06166, maskMove59), (EN.Certificate.SharedKeys.v06616, maskMove51), (EN.Certificate.SharedKeys.v08868, maskMove61), (EN.Certificate.SharedKeys.v09077, maskMove53), (EN.Certificate.SharedKeys.v09668, maskMove63), (EN.Certificate.SharedKeys.v10249, maskMove55), (EN.Certificate.SharedKeys.v10685, maskMove65), (EN.Certificate.SharedKeys.v10918, maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1972509) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01245, maskMove41), (EN.Certificate.SharedKeys.v04927, maskMove70), (EN.Certificate.SharedKeys.v05340, maskMove67), (EN.Certificate.SharedKeys.v05390, maskMove44), (EN.Certificate.SharedKeys.v05949, maskMove45), (EN.Certificate.SharedKeys.v08275, maskMove71), (EN.Certificate.SharedKeys.v08419, maskMove69), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v09003, maskMove49), (EN.Certificate.SharedKeys.v08315, maskMove60), (EN.Certificate.SharedKeys.v08868, maskMove61), (EN.Certificate.SharedKeys.v08467, maskMove52), (EN.Certificate.SharedKeys.v09077, maskMove53), (EN.Certificate.SharedKeys.v10400, maskMove64), (EN.Certificate.SharedKeys.v10685, maskMove65), (EN.Certificate.SharedKeys.v10721, maskMove56), (EN.Certificate.SharedKeys.v10918, maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1709079) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01242, maskMove41), (EN.Certificate.SharedKeys.v05144, maskMove72), (EN.Certificate.SharedKeys.v05617, maskMove68), (EN.Certificate.SharedKeys.v06138, maskMove46), (EN.Certificate.SharedKeys.v06551, maskMove47), (EN.Certificate.SharedKeys.v08275, maskMove71), (EN.Certificate.SharedKeys.v08419, maskMove69), (EN.Certificate.SharedKeys.v08762, maskMove48), (EN.Certificate.SharedKeys.v09003, maskMove49), (EN.Certificate.SharedKeys.v09536, maskMove62), (EN.Certificate.SharedKeys.v09668, maskMove63), (EN.Certificate.SharedKeys.v09709, maskMove54), (EN.Certificate.SharedKeys.v10249, maskMove55), (EN.Certificate.SharedKeys.v10400, maskMove64), (EN.Certificate.SharedKeys.v10685, maskMove65), (EN.Certificate.SharedKeys.v10721, maskMove56), (EN.Certificate.SharedKeys.v10918, maskMove57)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1881807) 67108864, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05177, maskMove73), (EN.Certificate.SharedKeys.v16298, maskMove74), (EN.Certificate.SharedKeys.v16959, maskMove75), (EN.Certificate.SharedKeys.v17049, maskMove76), (EN.Certificate.SharedKeys.v18542, maskMove77), (EN.Certificate.SharedKeys.v18145, maskMove78), (EN.Certificate.SharedKeys.v18877, maskMove79), (EN.Certificate.SharedKeys.v21978, maskMove80), (EN.Certificate.SharedKeys.v22599, maskMove81), (EN.Certificate.SharedKeys.v18242, maskMove82), (EN.Certificate.SharedKeys.v22211, maskMove83), (EN.Certificate.SharedKeys.v19088, maskMove84), (EN.Certificate.SharedKeys.v22794, maskMove85), (EN.Certificate.SharedKeys.v25691, maskMove86), (EN.Certificate.SharedKeys.v25914, maskMove87), (EN.Certificate.SharedKeys.v26052, maskMove88), (EN.Certificate.SharedKeys.v26833, maskMove89), (EN.Certificate.SharedKeys.v24146, maskMove90), (EN.Certificate.SharedKeys.v24212, maskMove91), (EN.Certificate.SharedKeys.v24741, maskMove92), (EN.Certificate.SharedKeys.v26428, maskMove93), (EN.Certificate.SharedKeys.v26497, maskMove94), (EN.Certificate.SharedKeys.v26607, maskMove95), (EN.Certificate.SharedKeys.v28129, maskMove96), (EN.Certificate.SharedKeys.v28250, maskMove97), (EN.Certificate.SharedKeys.v27435, maskMove98), (EN.Certificate.SharedKeys.v28308, maskMove99), (EN.Certificate.SharedKeys.v27748, maskMove100), (EN.Certificate.SharedKeys.v28427, maskMove101), (EN.Certificate.SharedKeys.v28527, maskMove102), (EN.Certificate.SharedKeys.v28648, maskMove103), (EN.Certificate.SharedKeys.v28769, maskMove104), (EN.Certificate.SharedKeys.v28913, maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-922473) 16777216, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05176, maskMove73), (EN.Certificate.SharedKeys.v16415, maskMove106), (EN.Certificate.SharedKeys.v16959, maskMove75), (EN.Certificate.SharedKeys.v18386, maskMove107), (EN.Certificate.SharedKeys.v18542, maskMove77), (EN.Certificate.SharedKeys.v18431, maskMove108), (EN.Certificate.SharedKeys.v18877, maskMove79), (EN.Certificate.SharedKeys.v22522, maskMove109), (EN.Certificate.SharedKeys.v22599, maskMove81), (EN.Certificate.SharedKeys.v22068, maskMove110), (EN.Certificate.SharedKeys.v22211, maskMove83), (EN.Certificate.SharedKeys.v22696, maskMove111), (EN.Certificate.SharedKeys.v22794, maskMove85), (EN.Certificate.SharedKeys.v25856, maskMove112), (EN.Certificate.SharedKeys.v25914, maskMove87), (EN.Certificate.SharedKeys.v26767, maskMove113), (EN.Certificate.SharedKeys.v26833, maskMove89), (EN.Certificate.SharedKeys.v22145, maskMove114), (EN.Certificate.SharedKeys.v24212, maskMove91), (EN.Certificate.SharedKeys.v25738, maskMove115), (EN.Certificate.SharedKeys.v26428, maskMove93), (EN.Certificate.SharedKeys.v26070, maskMove116), (EN.Certificate.SharedKeys.v26607, maskMove95), (EN.Certificate.SharedKeys.v28184, maskMove117), (EN.Certificate.SharedKeys.v28250, maskMove97), (EN.Certificate.SharedKeys.v28277, maskMove118), (EN.Certificate.SharedKeys.v28308, maskMove99), (EN.Certificate.SharedKeys.v28361, maskMove119), (EN.Certificate.SharedKeys.v28427, maskMove101), (EN.Certificate.SharedKeys.v28582, maskMove120), (EN.Certificate.SharedKeys.v28648, maskMove103), (EN.Certificate.SharedKeys.v28835, maskMove121), (EN.Certificate.SharedKeys.v28913, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (104525) 16777216, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05175, maskMove73), (EN.Certificate.SharedKeys.v16701, maskMove122), (EN.Certificate.SharedKeys.v17049, maskMove76), (EN.Certificate.SharedKeys.v18386, maskMove107), (EN.Certificate.SharedKeys.v18542, maskMove77), (EN.Certificate.SharedKeys.v21843, maskMove123), (EN.Certificate.SharedKeys.v21978, maskMove80), (EN.Certificate.SharedKeys.v22522, maskMove109), (EN.Certificate.SharedKeys.v22599, maskMove81), (EN.Certificate.SharedKeys.v18953, maskMove124), (EN.Certificate.SharedKeys.v19088, maskMove84), (EN.Certificate.SharedKeys.v22696, maskMove111), (EN.Certificate.SharedKeys.v22794, maskMove85), (EN.Certificate.SharedKeys.v26012, maskMove125), (EN.Certificate.SharedKeys.v26052, maskMove88), (EN.Certificate.SharedKeys.v26767, maskMove113), (EN.Certificate.SharedKeys.v26833, maskMove89), (EN.Certificate.SharedKeys.v24488, maskMove126), (EN.Certificate.SharedKeys.v24741, maskMove92), (EN.Certificate.SharedKeys.v25738, maskMove115), (EN.Certificate.SharedKeys.v26428, maskMove93), (EN.Certificate.SharedKeys.v28095, maskMove127), (EN.Certificate.SharedKeys.v28129, maskMove96), (EN.Certificate.SharedKeys.v28184, maskMove117), (EN.Certificate.SharedKeys.v28250, maskMove97), (EN.Certificate.SharedKeys.v27482, maskMove128), (EN.Certificate.SharedKeys.v27748, maskMove100), (EN.Certificate.SharedKeys.v28361, maskMove119), (EN.Certificate.SharedKeys.v28427, maskMove101), (EN.Certificate.SharedKeys.v28703, maskMove129), (EN.Certificate.SharedKeys.v28769, maskMove104), (EN.Certificate.SharedKeys.v28835, maskMove121), (EN.Certificate.SharedKeys.v28913, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1074371) 67108864, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05174, maskMove73), (EN.Certificate.SharedKeys.v17939, maskMove130), (EN.Certificate.SharedKeys.v18145, maskMove78), (EN.Certificate.SharedKeys.v18431, maskMove108), (EN.Certificate.SharedKeys.v18877, maskMove79), (EN.Certificate.SharedKeys.v21843, maskMove123), (EN.Certificate.SharedKeys.v21978, maskMove80), (EN.Certificate.SharedKeys.v22522, maskMove109), (EN.Certificate.SharedKeys.v22599, maskMove81), (EN.Certificate.SharedKeys.v25639, maskMove131), (EN.Certificate.SharedKeys.v25691, maskMove86), (EN.Certificate.SharedKeys.v25856, maskMove112), (EN.Certificate.SharedKeys.v25914, maskMove87), (EN.Certificate.SharedKeys.v26012, maskMove125), (EN.Certificate.SharedKeys.v26052, maskMove88), (EN.Certificate.SharedKeys.v26767, maskMove113), (EN.Certificate.SharedKeys.v26833, maskMove89), (EN.Certificate.SharedKeys.v25958, maskMove132), (EN.Certificate.SharedKeys.v26497, maskMove94), (EN.Certificate.SharedKeys.v26070, maskMove116), (EN.Certificate.SharedKeys.v26607, maskMove95), (EN.Certificate.SharedKeys.v28095, maskMove127), (EN.Certificate.SharedKeys.v28129, maskMove96), (EN.Certificate.SharedKeys.v28184, maskMove117), (EN.Certificate.SharedKeys.v28250, maskMove97), (EN.Certificate.SharedKeys.v28472, maskMove133), (EN.Certificate.SharedKeys.v28527, maskMove102), (EN.Certificate.SharedKeys.v28582, maskMove120), (EN.Certificate.SharedKeys.v28648, maskMove103), (EN.Certificate.SharedKeys.v28703, maskMove129), (EN.Certificate.SharedKeys.v28769, maskMove104), (EN.Certificate.SharedKeys.v28835, maskMove121), (EN.Certificate.SharedKeys.v28913, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1047943) 67108864, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05173, maskMove73), (EN.Certificate.SharedKeys.v18016, maskMove134), (EN.Certificate.SharedKeys.v18242, maskMove82), (EN.Certificate.SharedKeys.v22068, maskMove110), (EN.Certificate.SharedKeys.v22211, maskMove83), (EN.Certificate.SharedKeys.v18953, maskMove124), (EN.Certificate.SharedKeys.v19088, maskMove84), (EN.Certificate.SharedKeys.v22696, maskMove111), (EN.Certificate.SharedKeys.v22794, maskMove85), (EN.Certificate.SharedKeys.v25639, maskMove131), (EN.Certificate.SharedKeys.v25691, maskMove86), (EN.Certificate.SharedKeys.v25856, maskMove112), (EN.Certificate.SharedKeys.v25914, maskMove87), (EN.Certificate.SharedKeys.v26012, maskMove125), (EN.Certificate.SharedKeys.v26052, maskMove88), (EN.Certificate.SharedKeys.v26767, maskMove113), (EN.Certificate.SharedKeys.v26833, maskMove89), (EN.Certificate.SharedKeys.v27403, maskMove135), (EN.Certificate.SharedKeys.v27435, maskMove98), (EN.Certificate.SharedKeys.v28277, maskMove118), (EN.Certificate.SharedKeys.v28308, maskMove99), (EN.Certificate.SharedKeys.v27482, maskMove128), (EN.Certificate.SharedKeys.v27748, maskMove100), (EN.Certificate.SharedKeys.v28361, maskMove119), (EN.Certificate.SharedKeys.v28427, maskMove101), (EN.Certificate.SharedKeys.v28472, maskMove133), (EN.Certificate.SharedKeys.v28527, maskMove102), (EN.Certificate.SharedKeys.v28582, maskMove120), (EN.Certificate.SharedKeys.v28648, maskMove103), (EN.Certificate.SharedKeys.v28703, maskMove129), (EN.Certificate.SharedKeys.v28769, maskMove104), (EN.Certificate.SharedKeys.v28835, maskMove121), (EN.Certificate.SharedKeys.v28913, maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1030767) 16777216, #[(⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05172, maskMove0), (EN.Certificate.SharedKeys.v21785, maskMove1), (EN.Certificate.SharedKeys.v24146, maskMove2), (EN.Certificate.SharedKeys.v22145, maskMove3), (EN.Certificate.SharedKeys.v24212, maskMove4), (EN.Certificate.SharedKeys.v24488, maskMove5), (EN.Certificate.SharedKeys.v24741, maskMove6), (EN.Certificate.SharedKeys.v25738, maskMove7), (EN.Certificate.SharedKeys.v26428, maskMove8), (EN.Certificate.SharedKeys.v25958, maskMove9), (EN.Certificate.SharedKeys.v26497, maskMove10), (EN.Certificate.SharedKeys.v26070, maskMove11), (EN.Certificate.SharedKeys.v26607, maskMove12), (EN.Certificate.SharedKeys.v28095, maskMove13), (EN.Certificate.SharedKeys.v28129, maskMove14), (EN.Certificate.SharedKeys.v28184, maskMove15), (EN.Certificate.SharedKeys.v28250, maskMove16), (EN.Certificate.SharedKeys.v27403, maskMove17), (EN.Certificate.SharedKeys.v27435, maskMove18), (EN.Certificate.SharedKeys.v28277, maskMove19), (EN.Certificate.SharedKeys.v28308, maskMove20), (EN.Certificate.SharedKeys.v27482, maskMove21), (EN.Certificate.SharedKeys.v27748, maskMove22), (EN.Certificate.SharedKeys.v28361, maskMove23), (EN.Certificate.SharedKeys.v28427, maskMove24), (EN.Certificate.SharedKeys.v28472, maskMove25), (EN.Certificate.SharedKeys.v28527, maskMove26), (EN.Certificate.SharedKeys.v28582, maskMove27), (EN.Certificate.SharedKeys.v28648, maskMove28), (EN.Certificate.SharedKeys.v28703, maskMove29), (EN.Certificate.SharedKeys.v28769, maskMove30), (EN.Certificate.SharedKeys.v28835, maskMove31), (EN.Certificate.SharedKeys.v28913, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4061691) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01853, maskMove33), (EN.Certificate.SharedKeys.v05184, maskMove34), (EN.Certificate.SharedKeys.v06226, maskMove35), (EN.Certificate.SharedKeys.v07153, maskMove36), (EN.Certificate.SharedKeys.v08674, maskMove37), (EN.Certificate.SharedKeys.v08548, maskMove38), (EN.Certificate.SharedKeys.v09103, maskMove39), (EN.Certificate.SharedKeys.v11950, maskMove40), (EN.Certificate.SharedKeys.v12032, maskMove41), (EN.Certificate.SharedKeys.v09572, maskMove42), (EN.Certificate.SharedKeys.v12553, maskMove43), (EN.Certificate.SharedKeys.v09944, maskMove44), (EN.Certificate.SharedKeys.v12708, maskMove45), (EN.Certificate.SharedKeys.v12808, maskMove46), (EN.Certificate.SharedKeys.v12968, maskMove47), (EN.Certificate.SharedKeys.v13117, maskMove48), (EN.Certificate.SharedKeys.v13327, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1056419) 16777216, #[(⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01861, maskMove33), (EN.Certificate.SharedKeys.v04500, maskMove50), (EN.Certificate.SharedKeys.v06084, maskMove51), (EN.Certificate.SharedKeys.v06224, maskMove52), (EN.Certificate.SharedKeys.v08672, maskMove53), (EN.Certificate.SharedKeys.v06226, maskMove35), (EN.Certificate.SharedKeys.v08674, maskMove37), (EN.Certificate.SharedKeys.v09103, maskMove39), (EN.Certificate.SharedKeys.v12032, maskMove41), (EN.Certificate.SharedKeys.v12294, maskMove54), (EN.Certificate.SharedKeys.v12396, maskMove55), (EN.Certificate.SharedKeys.v12551, maskMove56), (EN.Certificate.SharedKeys.v12704, maskMove57), (EN.Certificate.SharedKeys.v12553, maskMove43), (EN.Certificate.SharedKeys.v12708, maskMove45), (EN.Certificate.SharedKeys.v12968, maskMove47), (EN.Certificate.SharedKeys.v13327, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-355525) 16777216, #[(⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01857, maskMove33), (EN.Certificate.SharedKeys.v04773, maskMove58), (EN.Certificate.SharedKeys.v06084, maskMove51), (EN.Certificate.SharedKeys.v07150, maskMove59), (EN.Certificate.SharedKeys.v08672, maskMove53), (EN.Certificate.SharedKeys.v07153, maskMove36), (EN.Certificate.SharedKeys.v08674, maskMove37), (EN.Certificate.SharedKeys.v11950, maskMove40), (EN.Certificate.SharedKeys.v12032, maskMove41), (EN.Certificate.SharedKeys.v07260, maskMove60), (EN.Certificate.SharedKeys.v12396, maskMove55), (EN.Certificate.SharedKeys.v09940, maskMove61), (EN.Certificate.SharedKeys.v12704, maskMove57), (EN.Certificate.SharedKeys.v09944, maskMove44), (EN.Certificate.SharedKeys.v12708, maskMove45), (EN.Certificate.SharedKeys.v13117, maskMove48), (EN.Certificate.SharedKeys.v13327, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2377645) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01854, maskMove33), (EN.Certificate.SharedKeys.v05181, maskMove62), (EN.Certificate.SharedKeys.v06224, maskMove52), (EN.Certificate.SharedKeys.v07150, maskMove59), (EN.Certificate.SharedKeys.v08672, maskMove53), (EN.Certificate.SharedKeys.v08548, maskMove38), (EN.Certificate.SharedKeys.v09103, maskMove39), (EN.Certificate.SharedKeys.v11950, maskMove40), (EN.Certificate.SharedKeys.v12032, maskMove41), (EN.Certificate.SharedKeys.v09568, maskMove63), (EN.Certificate.SharedKeys.v12551, maskMove56), (EN.Certificate.SharedKeys.v09940, maskMove61), (EN.Certificate.SharedKeys.v12704, maskMove57), (EN.Certificate.SharedKeys.v12808, maskMove46), (EN.Certificate.SharedKeys.v12968, maskMove47), (EN.Certificate.SharedKeys.v13117, maskMove48), (EN.Certificate.SharedKeys.v13327, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-16533) 16777216, #[(⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01852, maskMove33), (EN.Certificate.SharedKeys.v05990, maskMove64), (EN.Certificate.SharedKeys.v12294, maskMove54), (EN.Certificate.SharedKeys.v07260, maskMove60), (EN.Certificate.SharedKeys.v12396, maskMove55), (EN.Certificate.SharedKeys.v09568, maskMove63), (EN.Certificate.SharedKeys.v12551, maskMove56), (EN.Certificate.SharedKeys.v09940, maskMove61), (EN.Certificate.SharedKeys.v12704, maskMove57), (EN.Certificate.SharedKeys.v09572, maskMove42), (EN.Certificate.SharedKeys.v12553, maskMove43), (EN.Certificate.SharedKeys.v09944, maskMove44), (EN.Certificate.SharedKeys.v12708, maskMove45), (EN.Certificate.SharedKeys.v12808, maskMove46), (EN.Certificate.SharedKeys.v12968, maskMove47), (EN.Certificate.SharedKeys.v13117, maskMove48), (EN.Certificate.SharedKeys.v13327, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4967325) 67108864, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05184, maskMove0), (EN.Certificate.SharedKeys.v16299, maskMove65), (EN.Certificate.SharedKeys.v16961, maskMove66), (EN.Certificate.SharedKeys.v17051, maskMove67), (EN.Certificate.SharedKeys.v18544, maskMove68), (EN.Certificate.SharedKeys.v18146, maskMove69), (EN.Certificate.SharedKeys.v18879, maskMove70), (EN.Certificate.SharedKeys.v21979, maskMove71), (EN.Certificate.SharedKeys.v22601, maskMove72), (EN.Certificate.SharedKeys.v18244, maskMove73), (EN.Certificate.SharedKeys.v22214, maskMove74), (EN.Certificate.SharedKeys.v19091, maskMove75), (EN.Certificate.SharedKeys.v22798, maskMove76), (EN.Certificate.SharedKeys.v25693, maskMove77), (EN.Certificate.SharedKeys.v25915, maskMove78), (EN.Certificate.SharedKeys.v26056, maskMove79), (EN.Certificate.SharedKeys.v26834, maskMove80), (EN.Certificate.SharedKeys.v24147, maskMove2), (EN.Certificate.SharedKeys.v24214, maskMove4), (EN.Certificate.SharedKeys.v24744, maskMove6), (EN.Certificate.SharedKeys.v26430, maskMove8), (EN.Certificate.SharedKeys.v26498, maskMove10), (EN.Certificate.SharedKeys.v26608, maskMove12), (EN.Certificate.SharedKeys.v28130, maskMove14), (EN.Certificate.SharedKeys.v28251, maskMove16), (EN.Certificate.SharedKeys.v27439, maskMove18), (EN.Certificate.SharedKeys.v28309, maskMove81), (EN.Certificate.SharedKeys.v27752, maskMove22), (EN.Certificate.SharedKeys.v28428, maskMove24), (EN.Certificate.SharedKeys.v28528, maskMove26), (EN.Certificate.SharedKeys.v28649, maskMove28), (EN.Certificate.SharedKeys.v28770, maskMove30), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4067637) 67108864, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05183, maskMove0), (EN.Certificate.SharedKeys.v16416, maskMove82), (EN.Certificate.SharedKeys.v16961, maskMove66), (EN.Certificate.SharedKeys.v18388, maskMove83), (EN.Certificate.SharedKeys.v18544, maskMove68), (EN.Certificate.SharedKeys.v18433, maskMove84), (EN.Certificate.SharedKeys.v18879, maskMove70), (EN.Certificate.SharedKeys.v22524, maskMove85), (EN.Certificate.SharedKeys.v22601, maskMove72), (EN.Certificate.SharedKeys.v22070, maskMove86), (EN.Certificate.SharedKeys.v22214, maskMove74), (EN.Certificate.SharedKeys.v22700, maskMove87), (EN.Certificate.SharedKeys.v22798, maskMove76), (EN.Certificate.SharedKeys.v25857, maskMove88), (EN.Certificate.SharedKeys.v25915, maskMove78), (EN.Certificate.SharedKeys.v26768, maskMove89), (EN.Certificate.SharedKeys.v26834, maskMove80), (EN.Certificate.SharedKeys.v22147, maskMove3), (EN.Certificate.SharedKeys.v24214, maskMove4), (EN.Certificate.SharedKeys.v25740, maskMove7), (EN.Certificate.SharedKeys.v26430, maskMove8), (EN.Certificate.SharedKeys.v26071, maskMove11), (EN.Certificate.SharedKeys.v26608, maskMove12), (EN.Certificate.SharedKeys.v28185, maskMove15), (EN.Certificate.SharedKeys.v28251, maskMove16), (EN.Certificate.SharedKeys.v28278, maskMove90), (EN.Certificate.SharedKeys.v28309, maskMove81), (EN.Certificate.SharedKeys.v28362, maskMove23), (EN.Certificate.SharedKeys.v28428, maskMove24), (EN.Certificate.SharedKeys.v28583, maskMove27), (EN.Certificate.SharedKeys.v28649, maskMove28), (EN.Certificate.SharedKeys.v28836, maskMove31), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (271503) 67108864, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05182, maskMove0), (EN.Certificate.SharedKeys.v16706, maskMove91), (EN.Certificate.SharedKeys.v17051, maskMove67), (EN.Certificate.SharedKeys.v18388, maskMove83), (EN.Certificate.SharedKeys.v18544, maskMove68), (EN.Certificate.SharedKeys.v21844, maskMove92), (EN.Certificate.SharedKeys.v21979, maskMove71), (EN.Certificate.SharedKeys.v22524, maskMove85), (EN.Certificate.SharedKeys.v22601, maskMove72), (EN.Certificate.SharedKeys.v18956, maskMove93), (EN.Certificate.SharedKeys.v19091, maskMove75), (EN.Certificate.SharedKeys.v22700, maskMove87), (EN.Certificate.SharedKeys.v22798, maskMove76), (EN.Certificate.SharedKeys.v26016, maskMove94), (EN.Certificate.SharedKeys.v26056, maskMove79), (EN.Certificate.SharedKeys.v26768, maskMove89), (EN.Certificate.SharedKeys.v26834, maskMove80), (EN.Certificate.SharedKeys.v24494, maskMove5), (EN.Certificate.SharedKeys.v24744, maskMove6), (EN.Certificate.SharedKeys.v25740, maskMove7), (EN.Certificate.SharedKeys.v26430, maskMove8), (EN.Certificate.SharedKeys.v28096, maskMove13), (EN.Certificate.SharedKeys.v28130, maskMove14), (EN.Certificate.SharedKeys.v28185, maskMove15), (EN.Certificate.SharedKeys.v28251, maskMove16), (EN.Certificate.SharedKeys.v27487, maskMove21), (EN.Certificate.SharedKeys.v27752, maskMove22), (EN.Certificate.SharedKeys.v28362, maskMove23), (EN.Certificate.SharedKeys.v28428, maskMove24), (EN.Certificate.SharedKeys.v28704, maskMove29), (EN.Certificate.SharedKeys.v28770, maskMove30), (EN.Certificate.SharedKeys.v28836, maskMove31), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2415763) 67108864, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05181, maskMove0), (EN.Certificate.SharedKeys.v17940, maskMove95), (EN.Certificate.SharedKeys.v18146, maskMove69), (EN.Certificate.SharedKeys.v18433, maskMove84), (EN.Certificate.SharedKeys.v18879, maskMove70), (EN.Certificate.SharedKeys.v21844, maskMove92), (EN.Certificate.SharedKeys.v21979, maskMove71), (EN.Certificate.SharedKeys.v22524, maskMove85), (EN.Certificate.SharedKeys.v22601, maskMove72), (EN.Certificate.SharedKeys.v25636, maskMove96), (EN.Certificate.SharedKeys.v25693, maskMove77), (EN.Certificate.SharedKeys.v25857, maskMove88), (EN.Certificate.SharedKeys.v25915, maskMove78), (EN.Certificate.SharedKeys.v26016, maskMove94), (EN.Certificate.SharedKeys.v26056, maskMove79), (EN.Certificate.SharedKeys.v26768, maskMove89), (EN.Certificate.SharedKeys.v26834, maskMove80), (EN.Certificate.SharedKeys.v25959, maskMove9), (EN.Certificate.SharedKeys.v26498, maskMove10), (EN.Certificate.SharedKeys.v26071, maskMove11), (EN.Certificate.SharedKeys.v26608, maskMove12), (EN.Certificate.SharedKeys.v28096, maskMove13), (EN.Certificate.SharedKeys.v28130, maskMove14), (EN.Certificate.SharedKeys.v28185, maskMove15), (EN.Certificate.SharedKeys.v28251, maskMove16), (EN.Certificate.SharedKeys.v28473, maskMove25), (EN.Certificate.SharedKeys.v28528, maskMove26), (EN.Certificate.SharedKeys.v28583, maskMove27), (EN.Certificate.SharedKeys.v28649, maskMove28), (EN.Certificate.SharedKeys.v28704, maskMove29), (EN.Certificate.SharedKeys.v28770, maskMove30), (EN.Certificate.SharedKeys.v28836, maskMove31), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (302043) 33554432, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05180, maskMove0), (EN.Certificate.SharedKeys.v18011, maskMove97), (EN.Certificate.SharedKeys.v18244, maskMove73), (EN.Certificate.SharedKeys.v22070, maskMove86), (EN.Certificate.SharedKeys.v22214, maskMove74), (EN.Certificate.SharedKeys.v18956, maskMove93), (EN.Certificate.SharedKeys.v19091, maskMove75), (EN.Certificate.SharedKeys.v22700, maskMove87), (EN.Certificate.SharedKeys.v22798, maskMove76), (EN.Certificate.SharedKeys.v25636, maskMove96), (EN.Certificate.SharedKeys.v25693, maskMove77), (EN.Certificate.SharedKeys.v25857, maskMove88), (EN.Certificate.SharedKeys.v25915, maskMove78), (EN.Certificate.SharedKeys.v26016, maskMove94), (EN.Certificate.SharedKeys.v26056, maskMove79), (EN.Certificate.SharedKeys.v26768, maskMove89), (EN.Certificate.SharedKeys.v26834, maskMove80), (EN.Certificate.SharedKeys.v27408, maskMove17), (EN.Certificate.SharedKeys.v27439, maskMove18), (EN.Certificate.SharedKeys.v28278, maskMove90), (EN.Certificate.SharedKeys.v28309, maskMove81), (EN.Certificate.SharedKeys.v27487, maskMove21), (EN.Certificate.SharedKeys.v27752, maskMove22), (EN.Certificate.SharedKeys.v28362, maskMove23), (EN.Certificate.SharedKeys.v28428, maskMove24), (EN.Certificate.SharedKeys.v28473, maskMove25), (EN.Certificate.SharedKeys.v28528, maskMove26), (EN.Certificate.SharedKeys.v28583, maskMove27), (EN.Certificate.SharedKeys.v28649, maskMove28), (EN.Certificate.SharedKeys.v28704, maskMove29), (EN.Certificate.SharedKeys.v28770, maskMove30), (EN.Certificate.SharedKeys.v28836, maskMove31), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (551475) 33554432, #[(⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05179, maskMove0), (EN.Certificate.SharedKeys.v21786, maskMove1), (EN.Certificate.SharedKeys.v24147, maskMove2), (EN.Certificate.SharedKeys.v22147, maskMove3), (EN.Certificate.SharedKeys.v24214, maskMove4), (EN.Certificate.SharedKeys.v24494, maskMove5), (EN.Certificate.SharedKeys.v24744, maskMove6), (EN.Certificate.SharedKeys.v25740, maskMove7), (EN.Certificate.SharedKeys.v26430, maskMove8), (EN.Certificate.SharedKeys.v25959, maskMove9), (EN.Certificate.SharedKeys.v26498, maskMove10), (EN.Certificate.SharedKeys.v26071, maskMove11), (EN.Certificate.SharedKeys.v26608, maskMove12), (EN.Certificate.SharedKeys.v28096, maskMove13), (EN.Certificate.SharedKeys.v28130, maskMove14), (EN.Certificate.SharedKeys.v28185, maskMove15), (EN.Certificate.SharedKeys.v28251, maskMove16), (EN.Certificate.SharedKeys.v27408, maskMove17), (EN.Certificate.SharedKeys.v27439, maskMove18), (EN.Certificate.SharedKeys.v28278, maskMove90), (EN.Certificate.SharedKeys.v28309, maskMove81), (EN.Certificate.SharedKeys.v27487, maskMove21), (EN.Certificate.SharedKeys.v27752, maskMove22), (EN.Certificate.SharedKeys.v28362, maskMove23), (EN.Certificate.SharedKeys.v28428, maskMove24), (EN.Certificate.SharedKeys.v28473, maskMove25), (EN.Certificate.SharedKeys.v28528, maskMove26), (EN.Certificate.SharedKeys.v28583, maskMove27), (EN.Certificate.SharedKeys.v28649, maskMove28), (EN.Certificate.SharedKeys.v28704, maskMove29), (EN.Certificate.SharedKeys.v28770, maskMove30), (EN.Certificate.SharedKeys.v28836, maskMove31), (EN.Certificate.SharedKeys.v28914, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-403575) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00336, maskMove98), (EN.Certificate.SharedKeys.v01194, maskMove99), (EN.Certificate.SharedKeys.v01568, maskMove100), (EN.Certificate.SharedKeys.v02072, maskMove101), (EN.Certificate.SharedKeys.v02312, maskMove102), (EN.Certificate.SharedKeys.v02653, maskMove103), (EN.Certificate.SharedKeys.v02950, maskMove104), (EN.Certificate.SharedKeys.v03130, maskMove105), (EN.Certificate.SharedKeys.v03376, maskMove106)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-172691) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00334, maskMove98), (EN.Certificate.SharedKeys.v01881, maskMove107), (EN.Certificate.SharedKeys.v02441, maskMove108), (EN.Certificate.SharedKeys.v02569, maskMove109), (EN.Certificate.SharedKeys.v02823, maskMove110), (EN.Certificate.SharedKeys.v02653, maskMove103), (EN.Certificate.SharedKeys.v02950, maskMove104), (EN.Certificate.SharedKeys.v03130, maskMove105), (EN.Certificate.SharedKeys.v03376, maskMove106)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-57155) 2097152, #[(⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00352, maskMove98), (EN.Certificate.SharedKeys.v00912, maskMove111), (EN.Certificate.SharedKeys.v01487, maskMove112), (EN.Certificate.SharedKeys.v01568, maskMove100), (EN.Certificate.SharedKeys.v02312, maskMove102), (EN.Certificate.SharedKeys.v02441, maskMove108), (EN.Certificate.SharedKeys.v02823, maskMove110), (EN.Certificate.SharedKeys.v02950, maskMove104), (EN.Certificate.SharedKeys.v03376, maskMove106)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3888245) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00342, maskMove98), (EN.Certificate.SharedKeys.v01148, maskMove113), (EN.Certificate.SharedKeys.v01487, maskMove112), (EN.Certificate.SharedKeys.v02072, maskMove101), (EN.Certificate.SharedKeys.v02312, maskMove102), (EN.Certificate.SharedKeys.v02569, maskMove109), (EN.Certificate.SharedKeys.v02823, maskMove110), (EN.Certificate.SharedKeys.v03130, maskMove105), (EN.Certificate.SharedKeys.v03376, maskMove106)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-630437) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01869, maskMove0), (EN.Certificate.SharedKeys.v05191, maskMove1), (EN.Certificate.SharedKeys.v06254, maskMove2), (EN.Certificate.SharedKeys.v07140, maskMove3), (EN.Certificate.SharedKeys.v08695, maskMove4), (EN.Certificate.SharedKeys.v08560, maskMove5), (EN.Certificate.SharedKeys.v09115, maskMove6), (EN.Certificate.SharedKeys.v11955, maskMove7), (EN.Certificate.SharedKeys.v12044, maskMove8), (EN.Certificate.SharedKeys.v09546, maskMove9), (EN.Certificate.SharedKeys.v12554, maskMove10), (EN.Certificate.SharedKeys.v09916, maskMove11), (EN.Certificate.SharedKeys.v12683, maskMove12), (EN.Certificate.SharedKeys.v12761, maskMove13), (EN.Certificate.SharedKeys.v12974, maskMove14), (EN.Certificate.SharedKeys.v13070, maskMove15), (EN.Certificate.SharedKeys.v13333, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-509877) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01881, maskMove0), (EN.Certificate.SharedKeys.v04505, maskMove17), (EN.Certificate.SharedKeys.v06090, maskMove18), (EN.Certificate.SharedKeys.v06231, maskMove19), (EN.Certificate.SharedKeys.v08679, maskMove20), (EN.Certificate.SharedKeys.v06254, maskMove2), (EN.Certificate.SharedKeys.v08695, maskMove4), (EN.Certificate.SharedKeys.v09115, maskMove6), (EN.Certificate.SharedKeys.v12044, maskMove8), (EN.Certificate.SharedKeys.v12293, maskMove21), (EN.Certificate.SharedKeys.v12342, maskMove22), (EN.Certificate.SharedKeys.v12522, maskMove23), (EN.Certificate.SharedKeys.v12601, maskMove24), (EN.Certificate.SharedKeys.v12554, maskMove10), (EN.Certificate.SharedKeys.v12683, maskMove12), (EN.Certificate.SharedKeys.v12974, maskMove14), (EN.Certificate.SharedKeys.v13333, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (697767) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01876, maskMove0), (EN.Certificate.SharedKeys.v04760, maskMove25), (EN.Certificate.SharedKeys.v06090, maskMove18), (EN.Certificate.SharedKeys.v07104, maskMove26), (EN.Certificate.SharedKeys.v08679, maskMove20), (EN.Certificate.SharedKeys.v07140, maskMove3), (EN.Certificate.SharedKeys.v08695, maskMove4), (EN.Certificate.SharedKeys.v11955, maskMove7), (EN.Certificate.SharedKeys.v12044, maskMove8), (EN.Certificate.SharedKeys.v07229, maskMove27), (EN.Certificate.SharedKeys.v12342, maskMove22), (EN.Certificate.SharedKeys.v09814, maskMove28), (EN.Certificate.SharedKeys.v12601, maskMove24), (EN.Certificate.SharedKeys.v09916, maskMove11), (EN.Certificate.SharedKeys.v12683, maskMove12), (EN.Certificate.SharedKeys.v13070, maskMove15), (EN.Certificate.SharedKeys.v13333, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1384291) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01872, maskMove0), (EN.Certificate.SharedKeys.v05090, maskMove29), (EN.Certificate.SharedKeys.v06231, maskMove19), (EN.Certificate.SharedKeys.v07104, maskMove26), (EN.Certificate.SharedKeys.v08679, maskMove20), (EN.Certificate.SharedKeys.v08560, maskMove5), (EN.Certificate.SharedKeys.v09115, maskMove6), (EN.Certificate.SharedKeys.v11955, maskMove7), (EN.Certificate.SharedKeys.v12044, maskMove8), (EN.Certificate.SharedKeys.v09514, maskMove30), (EN.Certificate.SharedKeys.v12522, maskMove23), (EN.Certificate.SharedKeys.v09814, maskMove28), (EN.Certificate.SharedKeys.v12601, maskMove24), (EN.Certificate.SharedKeys.v12761, maskMove13), (EN.Certificate.SharedKeys.v12974, maskMove14), (EN.Certificate.SharedKeys.v13070, maskMove15), (EN.Certificate.SharedKeys.v13333, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-489285) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01868, maskMove0), (EN.Certificate.SharedKeys.v06040, maskMove31), (EN.Certificate.SharedKeys.v12293, maskMove21), (EN.Certificate.SharedKeys.v07229, maskMove27), (EN.Certificate.SharedKeys.v12342, maskMove22), (EN.Certificate.SharedKeys.v09514, maskMove30), (EN.Certificate.SharedKeys.v12522, maskMove23), (EN.Certificate.SharedKeys.v09814, maskMove28), (EN.Certificate.SharedKeys.v12601, maskMove24), (EN.Certificate.SharedKeys.v09546, maskMove9), (EN.Certificate.SharedKeys.v12554, maskMove10), (EN.Certificate.SharedKeys.v09916, maskMove11), (EN.Certificate.SharedKeys.v12683, maskMove12), (EN.Certificate.SharedKeys.v12761, maskMove13), (EN.Certificate.SharedKeys.v12974, maskMove14), (EN.Certificate.SharedKeys.v13070, maskMove15), (EN.Certificate.SharedKeys.v13333, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-676453) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01194, maskMove32), (EN.Certificate.SharedKeys.v04058, maskMove33), (EN.Certificate.SharedKeys.v04286, maskMove34), (EN.Certificate.SharedKeys.v05376, maskMove35), (EN.Certificate.SharedKeys.v05919, maskMove36), (EN.Certificate.SharedKeys.v06113, maskMove37), (EN.Certificate.SharedKeys.v06516, maskMove38), (EN.Certificate.SharedKeys.v08720, maskMove39), (EN.Certificate.SharedKeys.v08977, maskMove40), (EN.Certificate.SharedKeys.v05655, maskMove41), (EN.Certificate.SharedKeys.v06623, maskMove42), (EN.Certificate.SharedKeys.v08447, maskMove43), (EN.Certificate.SharedKeys.v09057, maskMove44), (EN.Certificate.SharedKeys.v09716, maskMove45), (EN.Certificate.SharedKeys.v10255, maskMove46), (EN.Certificate.SharedKeys.v10714, maskMove47), (EN.Certificate.SharedKeys.v10899, maskMove48)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1381973) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01185, maskMove32), (EN.Certificate.SharedKeys.v05190, maskMove49), (EN.Certificate.SharedKeys.v06179, maskMove50), (EN.Certificate.SharedKeys.v05655, maskMove41), (EN.Certificate.SharedKeys.v06623, maskMove42), (EN.Certificate.SharedKeys.v08303, maskMove51), (EN.Certificate.SharedKeys.v08847, maskMove52), (EN.Certificate.SharedKeys.v08447, maskMove43), (EN.Certificate.SharedKeys.v09057, maskMove44), (EN.Certificate.SharedKeys.v09543, maskMove53), (EN.Certificate.SharedKeys.v09674, maskMove54), (EN.Certificate.SharedKeys.v09716, maskMove45), (EN.Certificate.SharedKeys.v10255, maskMove46), (EN.Certificate.SharedKeys.v10381, maskMove55), (EN.Certificate.SharedKeys.v10664, maskMove56), (EN.Certificate.SharedKeys.v10714, maskMove47), (EN.Certificate.SharedKeys.v10899, maskMove48)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-10647) 4194304, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01199, maskMove32), (EN.Certificate.SharedKeys.v04006, maskMove57), (EN.Certificate.SharedKeys.v04286, maskMove34), (EN.Certificate.SharedKeys.v05277, maskMove58), (EN.Certificate.SharedKeys.v05919, maskMove36), (EN.Certificate.SharedKeys.v05589, maskMove59), (EN.Certificate.SharedKeys.v06516, maskMove38), (EN.Certificate.SharedKeys.v08399, maskMove60), (EN.Certificate.SharedKeys.v08977, maskMove40), (EN.Certificate.SharedKeys.v06179, maskMove50), (EN.Certificate.SharedKeys.v06623, maskMove42), (EN.Certificate.SharedKeys.v08847, maskMove52), (EN.Certificate.SharedKeys.v09057, maskMove44), (EN.Certificate.SharedKeys.v09674, maskMove54), (EN.Certificate.SharedKeys.v10255, maskMove46), (EN.Certificate.SharedKeys.v10664, maskMove56), (EN.Certificate.SharedKeys.v10899, maskMove48)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1361441) 33554432, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01190, maskMove32), (EN.Certificate.SharedKeys.v04915, maskMove61), (EN.Certificate.SharedKeys.v05277, maskMove58), (EN.Certificate.SharedKeys.v05376, maskMove35), (EN.Certificate.SharedKeys.v05919, maskMove36), (EN.Certificate.SharedKeys.v08240, maskMove62), (EN.Certificate.SharedKeys.v08399, maskMove60), (EN.Certificate.SharedKeys.v08720, maskMove39), (EN.Certificate.SharedKeys.v08977, maskMove40), (EN.Certificate.SharedKeys.v08303, maskMove51), (EN.Certificate.SharedKeys.v08847, maskMove52), (EN.Certificate.SharedKeys.v08447, maskMove43), (EN.Certificate.SharedKeys.v09057, maskMove44), (EN.Certificate.SharedKeys.v10381, maskMove55), (EN.Certificate.SharedKeys.v10664, maskMove56), (EN.Certificate.SharedKeys.v10714, maskMove47), (EN.Certificate.SharedKeys.v10899, maskMove48)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (587473) 33554432, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01187, maskMove32), (EN.Certificate.SharedKeys.v05116, maskMove63), (EN.Certificate.SharedKeys.v05589, maskMove59), (EN.Certificate.SharedKeys.v06113, maskMove37), (EN.Certificate.SharedKeys.v06516, maskMove38), (EN.Certificate.SharedKeys.v08240, maskMove62), (EN.Certificate.SharedKeys.v08399, maskMove60), (EN.Certificate.SharedKeys.v08720, maskMove39), (EN.Certificate.SharedKeys.v08977, maskMove40), (EN.Certificate.SharedKeys.v09543, maskMove53), (EN.Certificate.SharedKeys.v09674, maskMove54), (EN.Certificate.SharedKeys.v09716, maskMove45), (EN.Certificate.SharedKeys.v10255, maskMove46), (EN.Certificate.SharedKeys.v10381, maskMove55), (EN.Certificate.SharedKeys.v10664, maskMove56), (EN.Certificate.SharedKeys.v10714, maskMove47), (EN.Certificate.SharedKeys.v10899, maskMove48)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1808235) 67108864, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05191, maskMove64), (EN.Certificate.SharedKeys.v16300, maskMove65), (EN.Certificate.SharedKeys.v16962, maskMove66), (EN.Certificate.SharedKeys.v17050, maskMove67), (EN.Certificate.SharedKeys.v18546, maskMove68), (EN.Certificate.SharedKeys.v18147, maskMove69), (EN.Certificate.SharedKeys.v18880, maskMove70), (EN.Certificate.SharedKeys.v21980, maskMove71), (EN.Certificate.SharedKeys.v22603, maskMove72), (EN.Certificate.SharedKeys.v18243, maskMove73), (EN.Certificate.SharedKeys.v22212, maskMove74), (EN.Certificate.SharedKeys.v19089, maskMove75), (EN.Certificate.SharedKeys.v22795, maskMove76), (EN.Certificate.SharedKeys.v25687, maskMove77), (EN.Certificate.SharedKeys.v25916, maskMove78), (EN.Certificate.SharedKeys.v26053, maskMove79), (EN.Certificate.SharedKeys.v26835, maskMove80), (EN.Certificate.SharedKeys.v24151, maskMove81), (EN.Certificate.SharedKeys.v24219, maskMove82), (EN.Certificate.SharedKeys.v24743, maskMove83), (EN.Certificate.SharedKeys.v26436, maskMove84), (EN.Certificate.SharedKeys.v26505, maskMove85), (EN.Certificate.SharedKeys.v26615, maskMove86), (EN.Certificate.SharedKeys.v28131, maskMove87), (EN.Certificate.SharedKeys.v28252, maskMove88), (EN.Certificate.SharedKeys.v27436, maskMove89), (EN.Certificate.SharedKeys.v28309, maskMove90), (EN.Certificate.SharedKeys.v27749, maskMove91), (EN.Certificate.SharedKeys.v28429, maskMove92), (EN.Certificate.SharedKeys.v28529, maskMove93), (EN.Certificate.SharedKeys.v28650, maskMove94), (EN.Certificate.SharedKeys.v28771, maskMove95), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (131383) 67108864, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05190, maskMove64), (EN.Certificate.SharedKeys.v16420, maskMove97), (EN.Certificate.SharedKeys.v16962, maskMove66), (EN.Certificate.SharedKeys.v18392, maskMove98), (EN.Certificate.SharedKeys.v18546, maskMove68), (EN.Certificate.SharedKeys.v18437, maskMove99), (EN.Certificate.SharedKeys.v18880, maskMove70), (EN.Certificate.SharedKeys.v22528, maskMove100), (EN.Certificate.SharedKeys.v22603, maskMove72), (EN.Certificate.SharedKeys.v22069, maskMove101), (EN.Certificate.SharedKeys.v22212, maskMove74), (EN.Certificate.SharedKeys.v22698, maskMove102), (EN.Certificate.SharedKeys.v22795, maskMove76), (EN.Certificate.SharedKeys.v25860, maskMove103), (EN.Certificate.SharedKeys.v25916, maskMove78), (EN.Certificate.SharedKeys.v26769, maskMove104), (EN.Certificate.SharedKeys.v26835, maskMove80), (EN.Certificate.SharedKeys.v22152, maskMove105), (EN.Certificate.SharedKeys.v24219, maskMove82), (EN.Certificate.SharedKeys.v25745, maskMove106), (EN.Certificate.SharedKeys.v26436, maskMove84), (EN.Certificate.SharedKeys.v26076, maskMove107), (EN.Certificate.SharedKeys.v26615, maskMove86), (EN.Certificate.SharedKeys.v28186, maskMove108), (EN.Certificate.SharedKeys.v28252, maskMove88), (EN.Certificate.SharedKeys.v28278, maskMove109), (EN.Certificate.SharedKeys.v28309, maskMove90), (EN.Certificate.SharedKeys.v28363, maskMove110), (EN.Certificate.SharedKeys.v28429, maskMove92), (EN.Certificate.SharedKeys.v28584, maskMove111), (EN.Certificate.SharedKeys.v28650, maskMove94), (EN.Certificate.SharedKeys.v28837, maskMove112), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (670411) 67108864, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05189, maskMove64), (EN.Certificate.SharedKeys.v16702, maskMove113), (EN.Certificate.SharedKeys.v17050, maskMove67), (EN.Certificate.SharedKeys.v18392, maskMove98), (EN.Certificate.SharedKeys.v18546, maskMove68), (EN.Certificate.SharedKeys.v21845, maskMove114), (EN.Certificate.SharedKeys.v21980, maskMove71), (EN.Certificate.SharedKeys.v22528, maskMove100), (EN.Certificate.SharedKeys.v22603, maskMove72), (EN.Certificate.SharedKeys.v18955, maskMove115), (EN.Certificate.SharedKeys.v19089, maskMove75), (EN.Certificate.SharedKeys.v22698, maskMove102), (EN.Certificate.SharedKeys.v22795, maskMove76), (EN.Certificate.SharedKeys.v26013, maskMove116), (EN.Certificate.SharedKeys.v26053, maskMove79), (EN.Certificate.SharedKeys.v26769, maskMove104), (EN.Certificate.SharedKeys.v26835, maskMove80), (EN.Certificate.SharedKeys.v24490, maskMove117), (EN.Certificate.SharedKeys.v24743, maskMove83), (EN.Certificate.SharedKeys.v25745, maskMove106), (EN.Certificate.SharedKeys.v26436, maskMove84), (EN.Certificate.SharedKeys.v28097, maskMove118), (EN.Certificate.SharedKeys.v28131, maskMove87), (EN.Certificate.SharedKeys.v28186, maskMove108), (EN.Certificate.SharedKeys.v28252, maskMove88), (EN.Certificate.SharedKeys.v27483, maskMove119), (EN.Certificate.SharedKeys.v27749, maskMove91), (EN.Certificate.SharedKeys.v28363, maskMove110), (EN.Certificate.SharedKeys.v28429, maskMove92), (EN.Certificate.SharedKeys.v28705, maskMove120), (EN.Certificate.SharedKeys.v28771, maskMove95), (EN.Certificate.SharedKeys.v28837, maskMove112), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (321367) 33554432, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05188, maskMove64), (EN.Certificate.SharedKeys.v17933, maskMove121), (EN.Certificate.SharedKeys.v18147, maskMove69), (EN.Certificate.SharedKeys.v18437, maskMove99), (EN.Certificate.SharedKeys.v18880, maskMove70), (EN.Certificate.SharedKeys.v21845, maskMove114), (EN.Certificate.SharedKeys.v21980, maskMove71), (EN.Certificate.SharedKeys.v22528, maskMove100), (EN.Certificate.SharedKeys.v22603, maskMove72), (EN.Certificate.SharedKeys.v25638, maskMove122), (EN.Certificate.SharedKeys.v25687, maskMove77), (EN.Certificate.SharedKeys.v25860, maskMove103), (EN.Certificate.SharedKeys.v25916, maskMove78), (EN.Certificate.SharedKeys.v26013, maskMove116), (EN.Certificate.SharedKeys.v26053, maskMove79), (EN.Certificate.SharedKeys.v26769, maskMove104), (EN.Certificate.SharedKeys.v26835, maskMove80), (EN.Certificate.SharedKeys.v25962, maskMove123), (EN.Certificate.SharedKeys.v26505, maskMove85), (EN.Certificate.SharedKeys.v26076, maskMove107), (EN.Certificate.SharedKeys.v26615, maskMove86), (EN.Certificate.SharedKeys.v28097, maskMove118), (EN.Certificate.SharedKeys.v28131, maskMove87), (EN.Certificate.SharedKeys.v28186, maskMove108), (EN.Certificate.SharedKeys.v28252, maskMove88), (EN.Certificate.SharedKeys.v28474, maskMove124), (EN.Certificate.SharedKeys.v28529, maskMove93), (EN.Certificate.SharedKeys.v28584, maskMove111), (EN.Certificate.SharedKeys.v28650, maskMove94), (EN.Certificate.SharedKeys.v28705, maskMove120), (EN.Certificate.SharedKeys.v28771, maskMove95), (EN.Certificate.SharedKeys.v28837, maskMove112), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (640535) 33554432, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05187, maskMove64), (EN.Certificate.SharedKeys.v18017, maskMove125), (EN.Certificate.SharedKeys.v18243, maskMove73), (EN.Certificate.SharedKeys.v22069, maskMove101), (EN.Certificate.SharedKeys.v22212, maskMove74), (EN.Certificate.SharedKeys.v18955, maskMove115), (EN.Certificate.SharedKeys.v19089, maskMove75), (EN.Certificate.SharedKeys.v22698, maskMove102), (EN.Certificate.SharedKeys.v22795, maskMove76), (EN.Certificate.SharedKeys.v25638, maskMove122), (EN.Certificate.SharedKeys.v25687, maskMove77), (EN.Certificate.SharedKeys.v25860, maskMove103), (EN.Certificate.SharedKeys.v25916, maskMove78), (EN.Certificate.SharedKeys.v26013, maskMove116), (EN.Certificate.SharedKeys.v26053, maskMove79), (EN.Certificate.SharedKeys.v26769, maskMove104), (EN.Certificate.SharedKeys.v26835, maskMove80), (EN.Certificate.SharedKeys.v27404, maskMove126), (EN.Certificate.SharedKeys.v27436, maskMove89), (EN.Certificate.SharedKeys.v28278, maskMove109), (EN.Certificate.SharedKeys.v28309, maskMove90), (EN.Certificate.SharedKeys.v27483, maskMove119), (EN.Certificate.SharedKeys.v27749, maskMove91), (EN.Certificate.SharedKeys.v28363, maskMove110), (EN.Certificate.SharedKeys.v28429, maskMove92), (EN.Certificate.SharedKeys.v28474, maskMove124), (EN.Certificate.SharedKeys.v28529, maskMove93), (EN.Certificate.SharedKeys.v28584, maskMove111), (EN.Certificate.SharedKeys.v28650, maskMove94), (EN.Certificate.SharedKeys.v28705, maskMove120), (EN.Certificate.SharedKeys.v28771, maskMove95), (EN.Certificate.SharedKeys.v28837, maskMove112), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3515175) 67108864, #[(⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05186, maskMove64), (EN.Certificate.SharedKeys.v21791, maskMove127), (EN.Certificate.SharedKeys.v24151, maskMove81), (EN.Certificate.SharedKeys.v22152, maskMove105), (EN.Certificate.SharedKeys.v24219, maskMove82), (EN.Certificate.SharedKeys.v24490, maskMove117), (EN.Certificate.SharedKeys.v24743, maskMove83), (EN.Certificate.SharedKeys.v25745, maskMove106), (EN.Certificate.SharedKeys.v26436, maskMove84), (EN.Certificate.SharedKeys.v25962, maskMove123), (EN.Certificate.SharedKeys.v26505, maskMove85), (EN.Certificate.SharedKeys.v26076, maskMove107), (EN.Certificate.SharedKeys.v26615, maskMove86), (EN.Certificate.SharedKeys.v28097, maskMove118), (EN.Certificate.SharedKeys.v28131, maskMove87), (EN.Certificate.SharedKeys.v28186, maskMove108), (EN.Certificate.SharedKeys.v28252, maskMove88), (EN.Certificate.SharedKeys.v27404, maskMove126), (EN.Certificate.SharedKeys.v27436, maskMove89), (EN.Certificate.SharedKeys.v28278, maskMove109), (EN.Certificate.SharedKeys.v28309, maskMove90), (EN.Certificate.SharedKeys.v27483, maskMove119), (EN.Certificate.SharedKeys.v27749, maskMove91), (EN.Certificate.SharedKeys.v28363, maskMove110), (EN.Certificate.SharedKeys.v28429, maskMove92), (EN.Certificate.SharedKeys.v28474, maskMove124), (EN.Certificate.SharedKeys.v28529, maskMove93), (EN.Certificate.SharedKeys.v28584, maskMove111), (EN.Certificate.SharedKeys.v28650, maskMove94), (EN.Certificate.SharedKeys.v28705, maskMove120), (EN.Certificate.SharedKeys.v28771, maskMove95), (EN.Certificate.SharedKeys.v28837, maskMove112), (EN.Certificate.SharedKeys.v28915, maskMove96)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05168
end
